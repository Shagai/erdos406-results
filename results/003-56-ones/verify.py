#!/usr/bin/env python3
"""Offline entry point. Run from any directory using Python 3.10 or newer."""
from pathlib import Path
from hashlib import sha256
import os, sys, argparse, subprocess, gzip, shutil, json

ROOT = Path(__file__).resolve().parent
LEAN = ROOT/'lean'
CERT = ROOT/'certificates'
TREE = '9c0d24ff43f71fa9e9286946078395575ad57865b58c1435b3b983c42600188b'

def check(test,msg):
    if not test:
        raise ValueError(msg)

def unpack(work):
    raw=gzip.decompress((CERT/'traversal.txt.gz').read_bytes())
    check(sha256(raw).hexdigest()==TREE,'traversal checksum')
    check(raw.endswith((ROOT/'checks/rot54.txt').read_bytes()),'cap 54 transcript')
    path = work/'traversal.txt'
    if not path.exists():
        path.write_bytes(raw)
    check(path.read_bytes()==raw,'existing tree differs')
    print('PASS traversal SHA-256',TREE,flush=True)

def quick():
    for path in [ROOT/'checks/calculation.sha256',ROOT/'SHA256SUMS']:
        lines=path.read_text().splitlines()
        for row in lines:
            digest,rel=row.split('  ',1)
            target=(path.parent/rel).resolve()
            check(target.is_relative_to(path.parent),rel)
            check(sha256(target.read_bytes()).hexdigest()==digest,rel)
        print('PASS',path.name,len(lines),'digests')
    raw=gzip.decompress((CERT/'traversal.txt.gz').read_bytes())
    check(sha256(raw).hexdigest()==TREE,'traversal digest')
    check(raw.endswith((ROOT/'checks/rot54.txt').read_bytes()),'traversal summary')
    print('PASS traversal SHA-256',TREE)

def sources(work):
    sys.path.insert(0,str(LEAN))
    import audit
    out=work/'sources'
    checks=[]
    for mod,src,body,_ in audit.expected(audit.b.read_tree()):
        rel=mod.replace('.','/')+'.lean'
        name=out/rel
        name.parent.mkdir(parents=True,exist_ok=True)
        raw=src.read_bytes() if body is None else body.encode()
        name.write_bytes(raw)
        checks.append(sha256(raw).hexdigest()+'  '+rel)
    index='\n'.join(checks)+'\n'
    (out/'sources.sha256').write_text(index)
    check(index==(CERT/'sources.sha256').read_text(),'source index mismatch')
    print('PASS generated source set',len(checks),'modules',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['quick','core','full','audit','bridge','sources'])
    p.add_argument('directory',nargs='?',type=Path,help='empty scratch directory, except audit/bridge/resume')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--resume',action='store_true',help='reuse only your own local build')
    args=p.parse_args()
    if args.mode=='quick':
        quick()
        return
    if not args.directory or args.jobs<1:
        p.error('supply a scratch directory and positive job count')
    work=args.directory.resolve()
    work.mkdir(parents=True,exist_ok=True)
    if args.mode in ('core','full','sources') and any(work.iterdir()) and not args.resume:
        p.error('use a fresh directory or --resume after your own trusted local run')
    os.chdir(work)
    os.environ['ELAN_TOOLCHAIN']=(LEAN/'lean-toolchain').read_text().strip()
    check(shutil.which('lean') is not None,'Lean 4.28.0 required')
    os.environ['LEAN_PATH']=os.pathsep.join([str(work/'lib'),str(LEAN)])
    def run(script,*argv):
        subprocess.run([sys.executable,'-IB',str(LEAN/script),*argv],check=True)
    def compare(files):
        for name in files:
            check((work/name).read_bytes()==(CERT/name).read_bytes(),'reference mismatch '+name)
            print('PASS reproduced',name,flush=True)
    if args.mode=='bridge':
        run('audit.py','bridge')
        compare(['bridge-axioms.txt'])
        return
    if args.mode!='core':
        unpack(work)
    if args.mode=='sources':
        sources(work)
        return
    extra=['--resume'] if args.resume else []
    jobs=['--jobs',str(args.jobs)]
    if args.mode=='core':
        sys.path.insert(0,str(LEAN))
        import batch as b
        b.initialize()
        b.hand('Front',[],args.resume)
        b.hand('Middle',['Front'],args.resume)
        run('assemble.py','--core-only',*extra)
        run('audit.py','core')
        compare(['core-axioms.txt'])
        return
    if args.mode=='full':
        run('batch.py',*jobs,*extra)
        run('middle.py',*jobs,*extra)
        run('assemble.py',*jobs,*extra)
    run('audit.py','full')
    compare(['sources.sha256','core-axioms.txt','contracts.txt','axioms.txt','reachable.txt'])
    print('PASS full kernel proof and audit',flush=True)

if __name__=='__main__':
    main()
