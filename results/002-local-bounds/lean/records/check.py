"""Independently read the transcript counts into Lean and check their arithmetic."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGET = ROOT / '.lake' / 'records'
CERTS = ROOT.parent / 'certificates'
sys.path.insert(0, str(ROOT))
from audit import lint, run


def inputs():
    files = [f'{method}/{case}.txt' for method in ['units', 'exponents']
             for case in ['short', 'long']] + ['coverage.tsv']
    return {name: sha256((CERTS/name).read_bytes()).hexdigest() for name in files}


def main():
    run(['lake', 'build', 'Manuscript'])
    data = inputs()
    for name, digest in data.items():
        print(digest, name, flush=True)
    lean = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT, text=True).strip())/'bin'/'lean'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(TARGET), str(ROOT/'.lake/build/lib/lean')]))
    cmd = [str(lean), '-j1', '-s65536', '-DautoImplicit=false', '-DwarningAsError=true']
    (TARGET/'Certificates').mkdir(parents=True, exist_ok=True)
    for name in ['Transcripts', 'Recorded']:
        src = HERE/'Certificates'/(name+'.lean')
        out = TARGET/'Certificates'/(name+'.olean')
        lint(name, src.read_text(encoding='utf8'))
        run([*cmd, '-R', str(HERE), '-o', str(out), str(src)], env=env)
    main_checks = (ROOT/'Audit.lean').read_text(encoding='utf8')
    lines = ['import Certificates.Recorded', main_checks, 'open LocalBounds.Manuscript.Reports']
    for name in ['Consistent.units', 'short_consistent', 'long_consistent']:
        lines += ['#check '+name, '#print axioms '+name]
    audit = TARGET/'Check.lean'
    audit.write_text('\n'.join(lines)+'\n', encoding='utf8')
    run([*cmd, str(audit)], env=env)
    if data != inputs():
        raise RuntimeError('Transcripts changed during the audit')
    print('PASS transcript comparison only, depths 19 to 57')


if __name__ == '__main__':
    main()
