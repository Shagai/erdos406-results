#!/usr/bin/env python3
"""Build a local, source-only Lean dependency path from pinned Git checkouts.

This optional path avoids the Mathlib olean cache and Lake's automatic
dependency updates. It never modifies the input checkouts. ProofWidgets
uses its already prepared JavaScript resources, if present.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parents[1]
SRC = HERE/'lean'
ROOTS = {'batteries':'Batteries','Qq':'Qq','aesop':'Aesop','proofwidgets':'ProofWidgets',
         'Cli':'Cli','importGraph':'ImportGraph','LeanSearchClient':'LeanSearchClient','mathlib':'Mathlib'}
LEAN = 'dc2533473114eb8656439ff2b9335209784aa640'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages',type=Path,default=SRC/'.lake/packages',
                    help='directory containing the eight pinned Git packages')
    ap.add_argument('output',type=Path,help='new directory outside the package')
    args=ap.parse_args()
    packages=args.packages.resolve()
    out=args.output.resolve()
    require(not out.is_relative_to(HERE) and not out.is_relative_to(packages), 'choose an external output path')
    pins=json.loads((SRC/'lake-manifest.json').read_text())['packages']
    require({p['name'] for p in pins} == set(ROOTS) and len(pins)==len(ROOTS),'dependency inventory')
    actual=subprocess.check_output(['lean','--githash'],cwd=SRC,text=True).strip()
    require(actual==LEAN,'compiler mismatch')
    out.mkdir(parents=True,exist_ok=False)
    lakefile=['import Lake','open Lake DSL','package offline']
    for pin in pins:
        k=pin['name']
        checkout=packages/k
        rev=pin['rev']
        require(re.fullmatch('[0-9a-f]{40}',rev),k)
        require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=checkout,text=True).strip()==rev,k)
        snapshot=out/k
        snapshot.mkdir()
        tar=out/(k+'.tar')
        subprocess.run(['git','archive',rev,'--output',str(tar)],cwd=checkout,check=True)
        subprocess.run(['tar','-xf',tar,'-C',snapshot],check=True)
        require(not any(snapshot.rglob('*.olean')), 'prebuilt Lean object in '+k)
        print(k,rev,flush=True)
        if k=='proofwidgets':
            js=checkout/'.lake/build/js'
            if js.is_dir():
                shutil.copytree(js,snapshot/'.lake/build/js')
                for f in sorted(js.rglob('*.js')):
                    print(sha256(f.read_bytes()).hexdigest(),' ',f.relative_to(js))
        lakefile.extend(['lean_lib '+ROOTS[k]+' where',f'  srcDir := "{k}"'])
        if k=='mathlib':
            lakefile.append('  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]')
    require(not any(out.rglob('*.olean')),'cache present before build')
    lakefile.append('@[default_target] lean_lib Imports')
    (out/'lakefile.lean').write_text('\n'.join(lakefile)+'\n')
    shutil.copyfile(SRC/'lean-toolchain',out/'lean-toolchain')
    deps={x for p in [SRC/'BinomialDescent.lean',*(SRC/'BinomialDescent').rglob('*.lean'),SRC/'Contracts.lean']
          for x in re.findall(r'^import (Mathlib\.[\w.]+)',p.read_text(),re.M)}
    require(deps=={'Mathlib.Data.Nat.Digits','Mathlib.Data.Nat.Choose.Lucas','Mathlib.Data.Nat.Factorization.Basic','Mathlib.Tactic.Ring'},deps)
    (out/'Imports.lean').write_text(''.join('import '+x+'\n' for x in sorted(deps)))
    env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH'}}
    env.setdefault('LEAN_NUM_THREADS','3')
    subprocess.run(['lake','build','Imports'],cwd=out,env=env,check=True)
    print('Dependency path for verify.py --deps')
    print(out/'.lake/build/lib')


if __name__=='__main__':
    main()
