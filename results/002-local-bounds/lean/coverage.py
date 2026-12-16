"""Run the compiled Lean function on every root and require a complete transcript."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EXE = HERE / '.lake' / 'build' / 'bin' / 'replay'
ROOTS = {'short': 2187, 'long': 81}

def shard(item):
    name, lo, hi = item
    p = subprocess.run([str(EXE), name, str(lo), str(hi)], check=True, stdout=subprocess.PIPE)
    expected = ''.join(f'PASS {name} {i}\n' for i in range(lo, hi)).encode('ascii')
    if p.stdout != expected:
        raise RuntimeError(f'incomplete or unexpected transcript for {item}')
    print(f'{name} [{lo}, {hi}) passed', file=sys.stderr, flush=True)
    return p.stdout

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, choices=range(1, 17), default=4)
    parser.add_argument('--case', choices=['both', *ROOTS], default='both')
    args = parser.parse_args()
    subprocess.run([sys.executable, 'generate.py', '--check'], cwd=HERE, check=True)
    subprocess.run(['lake', 'build', 'replay'], cwd=HERE, check=True)
    paths = [HERE / s for s in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                                'LocalBounds/Engine.lean', 'LocalBounds/Tables.lean',
                                'Replay.lean', 'coverage.py', 'generate.py', '../certificates/starts.tsv')]
    inputs = {p: digest(p) for p in paths}
    binary = digest(EXE)
    for p, sha in inputs.items():
        print(f'{sha}  {p.relative_to(HERE)}')
    print(f'{binary}  compiled replay (platform-specific)', flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, n in ROOTS.items():
            if args.case not in ('both', name):
                continue
            block = 1 if name == 'long' else 81
            chunks = [(name, i, min(n, i+block)) for i in range(0, n, block)]
            transcript = b''.join(pool.map(shard, chunks))
            expected = ''.join(f'PASS {name} {i}\n' for i in range(n)).encode('ascii')
            if transcript != expected:
                raise RuntimeError(f'gaps or duplicates in {name}')
            print(f'PASS {name} {n} roots, stdout SHA-256 {hashlib.sha256(transcript).hexdigest()}', flush=True)
    if any(digest(p) != sha for p, sha in inputs.items()) or digest(EXE) != binary:
        raise RuntimeError('checker or tables changed during replay')
    print(f'PASS compiled Lean replay ({args.case}). This run is external to the Lean kernel.')

if __name__ == '__main__':
    main()
