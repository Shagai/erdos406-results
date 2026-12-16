"""Generate and kernel-check complete roots of the long search, in a half-open interval."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import time
from generate import (aggregate, block_name, descend, finish_root, get_points,
                      initial, labels, program, select)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = ROOT / '.lake' / 'wide'
LONG = ROOT / '.lake' / 'long'
MODULES = ['Search', 'Masks', 'Events', 'Transfer', 'Finish', 'Batch',
           'Bridge', 'Collect', 'Literal']
GENERATOR = TARGET / 'candidates'


def digest(p):
    h = sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def signature(lean):
    h = sha256(subprocess.check_output([str(lean), '--version']))
    files = [ROOT/'LocalBounds.lean', *sorted((ROOT/'LocalBounds').rglob('*.lean')),
             *(HERE/(name+'.lean') for name in MODULES),
             HERE/'generate.py', HERE/'codes.cpp',
             *sorted((LONG/'KernelLong').glob('*.lean'))]
    for p in files:
        h.update(p.relative_to(ROOT).as_posix().encode() + b'\0' + p.read_bytes())
    return h.hexdigest()


def quick_key(base):
    return sha256(base.encode()+b'\0'+(HERE/'Quick.lean').read_bytes()).hexdigest()


def specialize(source):
    return ('import Wide.Quick\n'+source).replace('@batch_sound ', '@Quick.batch_sound ')


def tools():
    lean = Path(subprocess.check_output(['lean', '--print-prefix'],
                                        cwd=ROOT, text=True).strip())/'bin'/'lean'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [
        TARGET, LONG, ROOT/'.lake/build/lib/lean'])))
    return lean, env


def build_generator():
    temp = GENERATOR.with_suffix(f'.{os.getpid()}')
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
                    '-Werror', str(HERE/'codes.cpp'), '-o', str(temp)], check=True)
    os.replace(temp, GENERATOR)


def stamp(key, src):
    return key + ':' + sha256(src).hexdigest() + ':'


def checked(key, mod, code):
    src = (TARGET / mod.replace('.', '/')).with_suffix('.lean')
    obj = src.with_suffix('.olean')
    cache = src.with_suffix('.ok')
    return (src.is_file() and src.read_bytes() == code and obj.is_file() and
            cache.is_file() and cache.read_text() == stamp(key, code) + digest(obj))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, choices=range(1, 11), default=3)
    parser.add_argument('--limit-file', type=Path,
                        help='Optional file with the current worker limit, from 1 through --jobs')
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--stop', type=int, default=81)
    parser.add_argument('--rebuild', action='store_true')
    parser.add_argument('--classic', action='store_true',
                        help='Use the original batch check without the equivalent specialization')
    parser.add_argument('--eager', action='store_true', help='Allow Lean to elaborate declarations asynchronously')
    args = parser.parse_args()
    if not 0 <= args.first < args.stop <= 81:
        parser.error('expected 0 <= first < stop <= 81')
    if not (LONG/'VerifiedLong.olean').is_file():
        parser.error('first run kernel/prove.py --case long and audit.py --case long')
    started = time.monotonic()
    lean, env = tools()
    key = signature(lean)
    print('Search inputs SHA-256', key, flush=True)
    block_key = key if args.classic else quick_key(key)
    if not args.classic:
        print('Specialized batch inputs SHA-256', block_key, flush=True)

    def workers():
        if args.limit_file is None:
            return args.jobs
        count = int(args.limit_file.read_text().strip())
        if not 1 <= count <= args.jobs:
            raise ValueError('Worker limit must be between 1 and --jobs')
        return count

    def build(mod, text, proof_key=key):
        code = text.encode()
        if not args.rebuild and checked(proof_key, mod, code):
            return
        if shutil.disk_usage(TARGET).free < 4 * 1024**3:
            raise RuntimeError('Low free space. Re-run after freeing space.')
        src = Path(mod.replace('.', '/')).with_suffix('.lean')
        obj = src.with_suffix('.olean')
        (TARGET/src).write_bytes(code)
        flags = [] if args.eager else ['-DElab.async=false']
        cmd = [str(lean), '-j1', '-s65536', '-DwarningAsError=true', *flags,
               '-o', str(obj), str(src)]
        result = subprocess.run(cmd, cwd=TARGET, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f'{mod} returned {result.returncode}\n{result.stdout[:2500]}')
        if (TARGET/src).read_bytes() != code:
            raise RuntimeError(f'changed source: {src}')
        (TARGET/src).with_suffix('.ok').write_text(stamp(proof_key, code) + digest(TARGET/obj))

    for name in ['Wide', 'KernelWide']:
        (TARGET/name).mkdir(parents=True, exist_ok=True)
    for name in MODULES:
        build('Wide.'+name, (HERE/(name+'.lean')).read_text(encoding='utf8'))
    if not args.classic:
        build('Wide.Quick', (HERE/'Quick.lean').read_text(encoding='utf8'), block_key)
    build_generator()
    points = get_points()
    build('KernelWide.Labels', labels(points))

    def report(line):
        print(f'{line}, elapsed {time.monotonic()-started:.1f}s', flush=True)

    report('Prepared 1024 mask constants')
    def jobs():
        for i in range(args.first, args.stop):
            rows = list(select(points, i))
            yield i, -1, rows, 0, 0
            for j, (xs, z, stride) in enumerate(descend(rows, 4, i, 81)):
                yield i, j, xs, z, stride

    def process(i, j, xs, z, stride):
        if j == -1:
            build(f'KernelWide.Input{i}', initial(i, xs))
        else:
            mod = block_name(i, j)
            src = (TARGET / mod.replace('.', '/')).with_suffix('.lean')
            if not args.rebuild and src.is_file() and checked(block_key, mod, src.read_bytes()):
                return
            code = program(GENERATOR, xs, 8, z, stride)
            build(mod, code if args.classic else specialize(code), block_key)

    def close(i):
        build(f'KernelWide.Root{i}', finish_root(i, list(select(points, i))))

    # Queue only a bounded number of blocks. As soon as all 81 blocks
    # and the input proof for one root pass, join that root in the same
    # worker pool. Slow final blocks need not stall unrelated roots.
    todo = jobs()
    counts = {}
    active = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        try:
            while True:
                while len(active) < workers():
                    item = next(todo, None)
                    if item is None:
                        break
                    active[pool.submit(process, *item)] = item[:2]
                if not active:
                    break
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in done:
                    i, j = active.pop(task)
                    task.result()
                    if j == -2:
                        report(f'Root {i} complete')
                        continue
                    counts[i] = counts.get(i, 0)+1
                    report(f'Root {i} input and blocks {counts[i]}/82')
                    if counts[i] == 82:
                        active[pool.submit(close, i)] = (i, -2)
        except BaseException:
            for task in active:
                task.cancel()
            raise
    if signature(lean) != key or (not args.classic and quick_key(key) != block_key):
        raise RuntimeError('Sources changed during the run')
    build(f'KernelWide.Range{args.first}_{args.stop}', aggregate(args.first, args.stop))
    report(f'Kernel completed roots [{args.first}, {args.stop})')


if __name__ == '__main__':
    main()
