"""Produce plain, readable Lean proof modules for a finite computation.

The generator supplies candidate lists and partitions the required goal.
Lean checks every equality. In particular neither the correctness of the
generator nor any coverage statistics from the paper enter the conclusion.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WIDTHS = {'small': 25000, 'short': 125000, 'long': 4782969}
PERIOD = 3**11
ROOTS = 3**7
PREFIXES = 3**4

def allowed(x):
    while x:
        x, digit = divmod(x, 3)
        if digit == 2:
            return False
    return True

def join(items, command):
    if len(items) == 1:
        return items[0]
    h = len(items)//2
    return f"({command} {join(items[:h], command)} {join(items[h:], command)})"

def render(case):
    if case == 'long':
        if __package__:
            from .long_proof import render as long_inputs
        else:
            from long_proof import render as long_inputs
        return long_inputs()
    width = WIDTHS[case]
    total = PERIOD + width
    ns = f'LocalBounds.Kernel.{case.capitalize()}'
    package = f'Kernel{case.capitalize()}'
    prelude = f"""
namespace {ns}
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
set_option autoImplicit false
"""
    def source(lines):
        return '\n'.join([*lines, f'end {ns}', ''])

    points = []
    a = 1
    for p in range(total):
        if allowed(a % (3**12)):
            points.append((p, a))
        a = 4*a % (3**57)
    points.reverse()
    chunks = []
    for p in range(0, total, 1000):
        n = min(1000, total-p)
        row = [(t, a) for t, a in points if p <= t < p+n]
        chunks.append((p, n, row))
    files = {}
    parts = []
    for idx in range(0, len(chunks), 20):
        name = 'Slice'+str(idx//20)
        lines = ['import LocalBounds.Blocks', prelude]
        for p, n, row in chunks[idx:idx+20]:
            lines += [f'def pts{p} : Points := {row}', f'theorem seg{p} : Segment {p} {n} pts{p} := by',
                      '  constructor', '  decide +kernel', '']
        files[name] = source(lines)
        parts.append(name)
    lines = [f'import {package}.{x}' for x in parts] + [prelude]
    def combined(ps):
        if len(ps) == 1:
            return 'pts'+str(ps[0][0])
        h = len(ps)//2
        return f'({combined(ps[h:])} ++ {combined(ps[:h])})'
    lines += [f'def points : Points := {combined(chunks)}', '',
              f'theorem scanned : Segment 0 {total} points :=',
              '  '+join([f'seg{p}' for p,_,_ in chunks], 'joinSegment')]
    files['Inputs'] = source(lines)
    for j in range(PREFIXES):
        kept = [(p,x) for p,x in points if allowed((x//3**12+j*x)%PREFIXES)]
        lines = [f'import {package}.Inputs', prelude,
                 f'def slice{j} : Points := {kept}',
                 f'theorem eq{j} : sieve {j} points = slice{j} := by decide +kernel']
        files[f'Filter{j}'] = source(lines)
    if case == 'short':
        return files
    blocks = []
    stride = 9
    for lo in range(0,ROOTS,stride):
        indices = range(lo,lo+stride)
        lines = [f'import {package}.Filter{i%PREFIXES}' for i in indices]
        lines.append(prelude)
        for i in indices:
            j = i % PREFIXES
            lines += [f'theorem root{i} : Batch {width} points {i} 1 :=',
                          f'  single (pts := slice{j}) eq{j} (by decide +kernel)']
        lines += [f'theorem batch{lo} : Batch {width} points {lo} {stride} :=',
                  '  '+join([f'root{i}' for i in indices],'join')]
        files[f'Batch{lo}'] = source(lines)
        blocks.append(lo)
    lines = [f'import {package}.Batch{x}' for x in blocks] + [prelude,
             f'theorem complete : Batch {width} points 0 {ROOTS} :=',
             '  '+join([f'batch{i}' for i in blocks],'join'),
             '', f'theorem checked : check (cfg {width}) shortTable = true :=',
             '  conclude scanned complete']
    files['Complete'] = source(lines)
    return files

def write(case):
    files = render(case)
    base = ROOT / '.lake' / case / ('Kernel'+case.capitalize())
    base.mkdir(parents=True, exist_ok=True)
    for name, code in files.items():
        path = base / (name + '.lean')
        if not path.exists() or path.read_bytes() != code.encode('utf8'):
            path.write_text(code, encoding='utf8')
    return files

if __name__ == '__main__':
    for name in WIDTHS:
        print(name, len(write(name)), 'Lean modules')
