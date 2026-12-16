"""Build and audit the core proof and, optionally, one completed kernel search."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from kernel.generate_proof import ROOT, render

ROOTS = {
    'small': ['Kernel.Small.checked', 'small_coverage', 'small_series', 'small_verified', 'small_full'],
}

def run(args, **kwargs):
    subprocess.run(args, cwd=ROOT, check=True, **kwargs)

def lint(name, code):
    # Defense in depth. Lean's transitive axiom check is the authoritative test.
    if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|'
                 r'sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b', code):
        raise RuntimeError(f'Unexpected declaration or proof shortcut in {name}')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=ROOTS, help='Requires kernel/prove.py for this case first')
    args = parser.parse_args()
    run([sys.executable, '-B', 'generate.py', '--check'])
    run([sys.executable, '-B', 'census.py', '--check'])
    run(['lean', '--version'])
    run(['lake', 'build', 'LocalBounds'])
    run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Tests.lean'])
    sources = [ROOT/'LocalBounds.lean', *sorted((ROOT/'LocalBounds').glob('*.lean'))]
    for p in sources + sorted((ROOT/'LocalBounds'/'Certificates').glob('*.lean')):
        lint(p.name, p.read_text(encoding='utf8'))
    if not args.case:
        run(['lake', 'env', 'lean', '-s65536', '-DwarningAsError=true', 'Audit.lean'])
        return
    case = args.case
    name = 'Verified' + case.capitalize()
    target = ROOT/'.lake'/case
    lean = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT, text=True).strip())/'bin'/'lean'
    stamp = sha256(subprocess.check_output([str(lean), '--version']))
    for p in sources[1:]:
        stamp.update(p.name.encode()+b'\0'+p.read_bytes())
    files = render(case)
    for mod, code in files.items():
        lint(mod, code)
        stamp.update(mod.encode()+b'\0'+code.encode())
    print('Proof inputs SHA-256', stamp.hexdigest(), flush=True)
    for mod, code in files.items():
        src = target / ('Kernel'+case.capitalize()) / (mod+'.lean')
        obj = src.with_suffix('.olean')
        if (not src.is_file() or src.read_bytes()!=code.encode() or not obj.is_file() or
                src.with_suffix('.ok').read_text() != stamp.hexdigest()+':'+sha256(obj.read_bytes()).hexdigest()):
            raise RuntimeError(f'Run kernel/prove.py --case {case} first. Missing or stale {mod}.')
    wrapper = ROOT / 'kernel' / (name+'.lean')
    lint(name, wrapper.read_text(encoding='utf8'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(target),str(ROOT/'.lake/build/lib/lean')]))
    cmd = [str(lean), '-s65536', '-DwarningAsError=true', '-DautoImplicit=false']
    run([*cmd, '-R', 'kernel', '-o', str(target/(name+'.olean')), str(wrapper)], env=env)
    lines = ['import '+name, (ROOT/'Audit.lean').read_text(encoding='utf8')]
    for r in ROOTS[case]:
        lines += ['#check LocalBounds.'+r, '#print axioms LocalBounds.'+r]
    audit = target / 'CheckAll.lean'
    audit.write_text('\n'.join(lines)+'\n', encoding='utf8')
    run([*cmd, str(audit)], env=env)

if __name__=='__main__':
    main()
