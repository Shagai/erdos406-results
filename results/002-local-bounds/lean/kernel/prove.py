"""Check the optional large kernel-only proof. Requires no native reflection."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import time
from generate_proof import ROOT, write, WIDTHS

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, choices=range(1, 11), default=3)
    parser.add_argument('--rebuild', action='store_true', help='Ignore all local completion stamps')
    parser.add_argument('--case', choices=WIDTHS, required=True)
    args = parser.parse_args()
    target = ROOT/'.lake'/args.case
    package = 'Kernel'+args.case.capitalize()
    subprocess.run(['lake', 'build', 'LocalBounds.Blocks', 'LocalBounds.Results'],
                   cwd=ROOT, check=True)
    files = write(args.case)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(target),str(ROOT/'.lake/build/lib/lean')]))
    lean = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT, text=True).strip())/'bin'/'lean'
    stamp = sha256(subprocess.check_output([str(lean), '--version']))
    for p in sorted((ROOT/'LocalBounds').glob('*.lean')):
        stamp.update(p.name.encode()+b'\0'+p.read_bytes())
    for mod, code in files.items():
        stamp.update(mod.encode()+b'\0'+code.encode())
    print('Proof inputs SHA-256',stamp.hexdigest(),flush=True)
    def compile_module(mod):
        src = Path(package) / (mod+'.lean')
        obj = src.with_suffix('.olean')
        cache = (target/src).with_suffix('.ok')
        if not args.rebuild and cache.is_file() and (target/obj).is_file():
            if cache.read_text()==stamp.hexdigest()+':'+sha256((target/obj).read_bytes()).hexdigest():
                return
        cmd = [str(lean), '-j1', '-s65536','-DwarningAsError=true', '-o', str(obj), str(src)]
        result = subprocess.run(cmd, cwd=target, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f'{mod} returned {result.returncode}\n{result.stdout[:2500]}')
        if (target/src).read_bytes()!=files[mod].encode():
            raise RuntimeError(f'changed source: {src}')
        cache.write_text(stamp.hexdigest()+':'+sha256((target/obj).read_bytes()).hexdigest())
    start = time.monotonic()
    for section in ['Basics', 'Slice', 'Inputs', 'Filter', 'Batch', 'Complete']:
        mods = [m for m in files if m.startswith(section)]
        if not mods:
            continue
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(compile_module, m) for m in mods]
            try:
                for i,task in enumerate(as_completed(tasks), 1):
                    task.result()
                    if i==1 or i%5==0 or i==len(tasks):
                        print(f'{section} {i}/{len(tasks)}, elapsed {time.monotonic()-start:.1f}s',flush=True)
            except BaseException:
                for task in tasks:
                    task.cancel()
                raise
    if args.case == 'short':
        import middle
        middle.run(lean,env,args.jobs,args.rebuild,stamp.hexdigest())
        return
    if args.case == 'long':
        print('Kernel checked the long scan and all 81 initial lists. The remaining 38 digits require a search.')
        return
    print(f'All 2187 roots at span {WIDTHS[args.case]} passed kernel reduction.',flush=True)

if __name__=='__main__':
    main()
