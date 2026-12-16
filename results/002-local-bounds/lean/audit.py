"""Build and audit the core proof and, optionally, one kernel computation."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from kernel.generate_proof import ROOT, render

ROOTS = {
    'long': ['Kernel.Long.scanned', 'Kernel.Long.selected', 'Kernel.Long.checked',
             'long_checked_iff', 'long_coverage_of_remaining'],
    'small': ['Kernel.Small.checked', 'small_coverage', 'small_series', 'small_verified', 'small_full'],
    'short': ['Wide.Mid.Proof.all_roots', 'Wide.Mid.Proof.certified', 'short_coverage',
              'short_series', 'both_series', 'first_two_rows',
              'short_full', 'short_labels_verified', 'short_all_digits',
              'theorem_one_after_short', 'corollary_after_short'],
}

def run(args, **kwargs):
    subprocess.run(args, cwd=ROOT, check=True, **kwargs)

def lint(name, code):
    # Defense in depth. Lean's transitive axiom check is the authoritative test.
    if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|'
                 r'sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b', code):
        raise RuntimeError(f'Unexpected declaration or proof shortcut in {name}')

def short_module(middle, points, i, code):
    """Rebuild all Lean terms using only the hexadecimal hint words on disk."""
    cs = [word for group in re.findall(rb'certificates% "([0-9a-f ]+)"', code)
          for word in group.decode('ascii').split()]
    if len(cs) != 729:
        raise RuntimeError(f'Expected exactly 3^6 hint words for root {i}')
    j = i % 81
    p = middle.Proof(['KernelWide.Labels', 'Wide.MidRoot', f'KernelShort.Filter{j}'])
    t = p.vector(list(middle.selected(points, i)), i, 6)
    passes = p.leaves(t, 6, i, 2187, cs)
    p.lines += [f'theorem checked{i} : Root {i} :=',
                f'  @root Kernel.Short.points Kernel.Short.slice{j} {i} {t} Kernel.Short.scanned',
                f'    Kernel.Short.eq{j} (by decide +kernel) {passes}']
    return p.source().replace('LocalBounds.Wide.Proof', 'LocalBounds.Wide.Mid.Proof').encode()


def verify_middle(input_hash):
    from kernel import middle
    key = middle.signature(input_hash)
    print('Four-position search SHA-256', key, flush=True)
    points = list(middle.points())
    base = middle.foundation(points)
    base['KernelShort.Complete'] = middle.complete()
    files = [*base, *(f'KernelShort.Pass{i}' for i in range(middle.ROOTS))]
    source_hash = sha256()
    for mod in files:
        if not middle.current(key, mod):
            raise RuntimeError(f'Missing or stale {mod}. Run kernel/prove.py --case short.')
        code = middle.source_path(mod).read_bytes()
        if mod in base:
            expected = base[mod].encode()
            lint(mod, code.decode())
        else:
            expected = short_module(middle, points, int(mod.split('Pass')[1]), code)
        if expected != code:
            raise RuntimeError(f'Unexpected {mod}')
        source_hash.update(mod.encode()+b'\0'+code)
    print('Ordered proof sources SHA-256', source_hash.hexdigest(), flush=True)


def verify_inputs(case, lean):
    target = ROOT/'.lake'/case
    stamp = sha256(subprocess.check_output([str(lean), '--version']))
    for p in sorted((ROOT/'LocalBounds').glob('*.lean')):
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
    if case == 'short':
        verify_middle(stamp.hexdigest())


def check_base():
    run([sys.executable, '-B', 'generate.py', '--check'])
    run([sys.executable, '-B', 'census.py', '--check'])
    run([sys.executable, '-B', 'coordinates.py', '--check'])
    run([sys.executable, '-B', 'initial.py', '--check'])
    run(['lean', '--version'])
    run(['lake', 'build', 'LocalBounds', 'Manuscript'])
    run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Tests.lean'])
    sources = [ROOT/'LocalBounds.lean', *sorted((ROOT/'LocalBounds').glob('*.lean'))]
    for p in sources + sorted((ROOT/'LocalBounds'/'Certificates').glob('*.lean')):
        lint(p.name, p.read_text(encoding='utf8'))
    for p in [ROOT/'Manuscript.lean', *sorted((ROOT/'Manuscript').glob('*.lean'))]:
        lint(p.name, p.read_text(encoding='utf8'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=ROOTS, help='Requires kernel/prove.py for this case first')
    args = parser.parse_args()
    check_base()
    if not args.case:
        run(['lake', 'env', 'lean', '-s65536', '-DwarningAsError=true', 'Audit.lean'])
        return
    case = args.case
    name = 'Verified' + case.capitalize()
    target = ROOT/'.lake'/case
    lean = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT, text=True).strip())/'bin'/'lean'
    verify_inputs(case, lean)
    wrapper = ROOT / 'kernel' / (name+'.lean')
    lint(name, wrapper.read_text(encoding='utf8'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(target),str(ROOT/'.lake/build/lib/lean')]))
    cmd = [str(lean), '-s65536', '-DwarningAsError=true', '-DautoImplicit=false']
    if case == 'short':
        run([*cmd, 'kernel/wide/Tests.lean'], env=env)
        run([*cmd, 'kernel/wide/MidTests.lean'], env=env)
    run([*cmd, '-R', 'kernel', '-o', str(target/(name+'.olean')), str(wrapper)], env=env)
    lines = ['import '+name, (ROOT/'Audit.lean').read_text(encoding='utf8')]
    for r in ROOTS[case]:
        lines += ['#check LocalBounds.'+r, '#print axioms LocalBounds.'+r]
    audit = target / 'CheckAll.lean'
    audit.write_text('\n'.join(lines)+'\n', encoding='utf8')
    run([*cmd, str(audit)], env=env)

if __name__=='__main__':
    main()
