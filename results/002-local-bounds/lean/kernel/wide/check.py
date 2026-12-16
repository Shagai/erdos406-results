"""Check long proof sources, rebuild their join and audit transitive axioms."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

from generate import (Proof, aggregate, block_name, descend, finish_root,
                      get_points, initial, labels, select)
from run import HERE, ROOT, TARGET, LONG, MODULES, checked, signature, stamp, digest, tools, quick_key, specialize

sys.path.insert(1, str(ROOT))
from audit import lint, verify_inputs, check_base

SHORT = ROOT/'.lake'/'short'
HINTS = re.compile(rb'certificates% "([a-f0-9 ]+)"')
FULL = ['long_coverage', 'long_series', 'long_labels_verified', 'short_labels_verified',
        'theorem_one_verified', 'ordinary_corollary_verified', 'all_digits_verified',
        'censuses_verified', 'theorem_one_explicit', 'ordinary_corollary_explicit']


def reconstruct(code, xs, z, stride):
    # The only fields taken on input here are hex numeral strings. Extract
    # those literals, regenerate all statements, vectors, terms and joins,
    # and compare the whole source. Lean checks the hints themselves.
    cs = [item for group in HINTS.findall(code) for item in group.decode('ascii').split()]
    if len(cs) != 6561:
        raise RuntimeError('Expected exactly 3^8 hint words in this block')
    p = Proof(['KernelWide.Labels', 'Wide.Bridge'])
    p.prove(xs, 8, z, stride, cs)
    fast = code.startswith(b'import Wide.Quick\n')
    return (specialize(p.source()) if fast else p.source()).encode(), fast


def check_source(key, mod, expected, ledger):
    if not checked(key, mod, expected):
        raise RuntimeError(f'Missing, stale or noncanonical proof module {mod}')
    ledger.update(mod.encode()+b'\0'+sha256(expected).digest())


def inspect_range(lean, lo, hi):
    key = signature(lean)
    print('Search inputs SHA-256', key, flush=True)
    fast_key = quick_key(key)
    print('Specialized batch inputs SHA-256', fast_key, flush=True)
    used_fast = False
    points = get_points()
    for m in MODULES:
        code = (HERE/(m+'.lean')).read_bytes()
        lint(m, code.decode())
        check_source(key, 'Wide.'+m, code, sha256())
    check_source(key, 'KernelWide.Labels', labels(points).encode(), sha256())
    for i in range(lo,hi):
        rows = list(select(points,i))
        ledger = sha256()
        count_fast = 0
        check_source(key, f'KernelWide.Input{i}', initial(i, rows).encode(), ledger)
        for j, (xs, z, stride) in enumerate(descend(rows, 4, i, 81)):
            mod = block_name(i,j)
            path = (TARGET/mod.replace('.','/')).with_suffix('.lean')
            data, fast = reconstruct(path.read_bytes(), xs, z, stride)
            check_source(fast_key if fast else key, mod, data, ledger)
            count_fast += int(fast)
            if fast and not used_fast:
                code = (HERE/'Quick.lean').read_bytes()
                lint('Quick', code.decode())
                check_source(fast_key, 'Wide.Quick', code, sha256())
                used_fast = True
        check_source(key, f'KernelWide.Root{i}', finish_root(i, rows).encode(), ledger)
        print(f'Root {i:02} specialized {count_fast:02}/81 sources SHA-256 {ledger.hexdigest()}', flush=True)
    return key, fast_key, used_fast


def check_shared_modules():
    # One module name must have the same meaning in all three calculations.
    # Compare both the sources and the objects before importing them together.
    from kernel.middle import WIDE
    shared = [(LONG, 'KernelLong/Basics'), (TARGET, 'KernelWide/Labels')]
    shared += [(TARGET, 'Wide/'+name) for name in WIDE]
    for directory, stem in shared:
        for ext in ['.lean', '.olean']:
            if digest(SHORT/(stem+ext)) != digest(directory/(stem+ext)):
                raise RuntimeError(f'Different builds of shared module {stem}{ext}')
    print(f'Shared sources and objects agree for {len(shared)} modules', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--stop', type=int, default=81)
    parser.add_argument('--with-short', action='store_true',
                        help='Combine a prefix with VerifiedShort. Automatic for the full range.')
    args = parser.parse_args()
    lo, hi = args.first, args.stop
    if not 0 <= lo < hi <= 81:
        parser.error('expected 0 <= first < stop <= 81')
    if args.with_short and lo:
        parser.error('--with-short requires a prefix beginning at 0')
    full = lo == 0 and hi == 81
    combine = args.with_short or full
    lean, env = tools()
    check_base()
    verify_inputs('long', lean)
    if combine:
        verify_inputs('short', lean)
        env['LEAN_PATH'] += os.pathsep+str(SHORT)
    key, fast_key, used_fast = inspect_range(lean, lo, hi)
    flags = [str(lean), '-j1','-s65536','-DwarningAsError=true','-DautoImplicit=false']
    def compile_src(src, obj=None, root=None):
        cmd = flags+(['-R',str(root)] if root else [])+(['-o',str(obj)] if obj else [])+[str(src)]
        subprocess.run(cmd, cwd=TARGET, env=env, check=True)

    def wrapper(name):
        src = ROOT/'kernel'/(name+'.lean')
        lint(name,src.read_text(encoding='utf8'))
        compile_src(src, TARGET/(name+'.olean'), ROOT/'kernel')

    compile_src(HERE/'Tests.lean')
    if lo <= 6 < hi:
        compile_src(HERE/'LongTest.lean')
    # Check the range join afresh, even if a cached object exists.
    name = f'Range{lo}_{hi}'
    mod = 'KernelWide.'+name
    src = TARGET/'KernelWide'/(name+'.lean')
    data = aggregate(lo, hi).encode()
    src.write_bytes(data)
    obj = src.with_suffix('.olean')
    compile_src(src,obj,TARGET)
    src.with_suffix('.ok').write_text(stamp(key,data)+digest(obj))
    imports = ['import '+mod]
    statements = []
    checks = ['Wide.Proof.'+f'range{lo}_{hi}', 'Wide.covered', 'Wide.series',
              'Wide.upper_five', 'Wide.upper_four', 'Wide.full']
    if used_fast:
        checks += ['Wide.Quick.batch_eq', 'Wide.Quick.batch_sound']
    if combine:
        # Lean finds a namespace in one directory. Rebuild the three
        # short-only support modules alongside the common Wide modules.
        for mid in ['Mid', 'MidSound', 'MidRoot']:
            src = TARGET/'Wide'/(mid+'.lean')
            src.write_bytes((HERE/(mid+'.lean')).read_bytes())
            compile_src(src,src.with_suffix('.olean'),TARGET)
        check_shared_modules()
        wrapper('VerifiedShort')
        wrapper('Conclusions')
        imports += ['import Conclusions']
        checks += ['first_two_rows', 'short_all_digits', 'after_prefix']
        if full:
            wrapper('VerifiedWide')
            imports += ['import VerifiedWide']
            checks += FULL
        else:
            statements += [
                f'theorem LocalBounds.after_{hi} (tail : Wide.Roots {hi} {81-hi}) :',
                '    PaperBounds ∧ OrdinaryCorollary ∧',
                '    Certificates.ExactSeries 4782969 5 57 Certificates.longPages :=',
                f'  after_prefix (by decide) Wide.Proof.range0_{hi} tail',
            ]
            checks += [f'after_{hi}']
    audit = TARGET/f'Check{lo}_{hi}.lean'
    main_checks = (ROOT/'Audit.lean').read_text(encoding='utf8')
    lines = imports+[main_checks]+statements
    lines += ['#check LocalBounds.'+r for r in checks]
    # The project-wide Lean command above visits every imported declaration.
    # Also traverse the named mathematical conclusions individually.
    ax = (['theorem_one_explicit', 'ordinary_corollary_explicit', 'all_digits_verified',
           'censuses_verified', 'theorem_one_explicit', 'ordinary_corollary_explicit'] if full else [checks[0]]+([checks[-1]] if combine else []))
    lines += ['#print axioms LocalBounds.'+r for r in ax]
    audit.write_text('\n'.join(lines)+'\n',encoding='utf8')
    compile_src(audit)
    if signature(lean) != key or quick_key(key) != fast_key:
        raise RuntimeError('Inputs changed during verification')
    print(f'PASS verified long roots [{lo},{hi}), {81*(hi-lo)} blocks',flush=True)


if __name__=='__main__':
    main()
