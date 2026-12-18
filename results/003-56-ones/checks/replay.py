"""Numerical replication. None of these programs is an oracle in the proof."""
from pathlib import Path
from hashlib import sha256
import subprocess, gzip, sys, os, shlex, argparse, tempfile

ROOT=Path(__file__).resolve().parent
CERT=ROOT.parent/'certificates'
CXX=shlex.split(os.environ.get('CXX','clang++'))
FLAGS=['-std=c++17','-O3','-Wall','-Wextra','-Werror']

def test(ok,what):
    if not ok:
        raise RuntimeError(what)
    print('PASS',what,flush=True)

def build(src,out,extra=()):
    subprocess.run([*CXX,*FLAGS,str(src),*extra,'-o',str(out)],check=True)

def output(*args):
    return subprocess.check_output(list(args))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--gmp',action='store_true',help='run the separate GMP arithmetic replay')
    p.add_argument('--gmp-only',action='store_true')
    args=p.parse_args()
    for row in (ROOT/'calculation.sha256').read_text().splitlines():
        expected,src=row.split('  ',1)
        test(expected==sha256((ROOT/src).read_bytes()).hexdigest(),src)
    raw=gzip.decompress((CERT/'traversal.txt.gz').read_bytes())
    tail=(ROOT/'rot54.txt').read_bytes()
    test(raw.endswith(tail),'terminal counters')
    print(output(*CXX,'--version').decode().splitlines()[0],flush=True)
    print('Python',sys.version.split()[0],flush=True)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        if not args.gmp_only:
            build(ROOT/'probe.cpp',tmp/'probe',['-O2','-fsanitize=undefined','-fno-sanitize-recover=all'])
            result=output(sys.executable,'-IB',ROOT/'controls.py',tmp/'probe')
            test(result==(ROOT/'controls.txt').read_bytes(),'UBSan adapter and 4565 controls')
            build(ROOT/'rotations.cpp',tmp/'run',['-Wconversion'])
            for n in ('52','54'):
                out=output(tmp/'run',n)
                test(out==(ROOT/('rot'+n+'.txt')).read_bytes(),f'four-length cap {n}')
            (tmp/'emit.cpp').write_bytes(output(sys.executable,'-IB',ROOT/'emit.py'))
            build(tmp/'emit.cpp',tmp/'emit')
            trace=output(tmp/'emit','54')
            test(trace==raw,'entire certificate '+sha256(trace).hexdigest())
        if args.gmp or args.gmp_only:
            print('GMP',output('pkg-config','--modversion','gmpxx').decode().strip(),flush=True)
            inc=output('pkg-config','--variable=includedir','gmpxx').decode().strip()
            libs=shlex.split(output('pkg-config','--libs','gmpxx').decode())
            build(ROOT/'reconstruct.cpp',tmp/'big',['-isystem',inc,*libs])
            replay=subprocess.run([tmp/'big'],capture_output=True,check=True)
            test(replay.stdout==raw[:-len(tail)],'GMP survivor tree '+sha256(replay.stdout).hexdigest())
            test(replay.stderr==(ROOT/'gmp.txt').read_bytes(),'GMP independent counts and minimum')

if __name__=='__main__':
    main()
