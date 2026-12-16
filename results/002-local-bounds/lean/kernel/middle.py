"""Propose hints for the 125000 span and connect the 2187 certified roots.

The short window can use the fourth register, ignoring the diameter until
the leaf search. Each bit vector and all final cases are checked in Lean.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess
import time

if __package__:
    from .generate_proof import ROOT, ROOTS, join
    from .wide.generate import Proof, allowed, descend, labels
else:
    from generate_proof import ROOT, ROOTS, join
    from wide.generate import Proof, allowed, descend, labels

BASE = ROOT/'kernel'
TARGET = ROOT/'.lake'/'short'
WIDE = ['Search', 'Masks', 'Events', 'Transfer', 'Finish', 'Batch', 'Bridge',
        'Literal', 'Mid', 'MidSound', 'MidRoot']


def points():
    a = 1
    for p in range(302147):
        if allowed(a % (3**12)):
            yield p, a
        a = 4*a % (3**57)


def selected(data, i):
    for p,a in data:
        q = a//(3**12) + i*a
        if allowed(q % 2187):
            yield p, (q//2187) % (3**38), a % (3**38)


@lru_cache(None)
def pattern(w, h):
    size = 3**h
    inv = pow(w,-1,size)
    mask = 1
    top = (1<<size)-1
    for k in range(h):
        n = inv*3**k % size
        mask |= ((mask<<n) | (mask>>(size-n))) & top
    return mask | (mask<<size), inv, top


def rolled(q,w,h):
    size = 3**h
    value, inv, top = pattern(w%size,h)
    return (value >> (q*inv % size)) & top


def four(terms):
    a = b = c = d = 0
    for x in terms:
        d |= c&x
        c |= b&x
        b |= a&x
        a |= x
    return d


def bits(n):
    while n:
        v = n & -n
        yield v.bit_length()-1
        n ^= v


def hint(rows):
    masks = [rolled(q,w,11) for _,q,w in rows]
    bad = four(masks)
    candidates = list(bits(bad))
    slots = max(2,len(candidates))
    while len({r%slots for r in candidates}) != len(candidates):
        slots += 1
    if slots >= 65536:
        raise RuntimeError('slot overflow')
    code, offset = slots, 16
    stage = []
    for (_,q,w),term in zip(rows,masks):
        rs = list(bits(term&bad))
        if not rs:
            continue
        if len(rs)>1:
            code |= (len(rs)+177147)<<offset
            offset += 18
        out = 0
        for r in rs:
            code |= r<<offset
            offset += 18
            out |= rolled((q+r*w)//177147,w,5) << ((r%slots)*243)
        stage.append(out)
    extra = four(stage)
    if extra:
        code |= len(candidates)<<offset
        offset += 16
        for r in candidates:
            hits = (extra>>((r%slots)*243)) & ((1<<243)-1)
            code |= (r | max(hits.bit_length()-1,0)<<18)<<offset
            offset += 26
    return format(code,'x')


def foundation(data):
    components = {'KernelLong.Basics':(BASE/'LongInputs.lean').read_text(encoding='utf8')}
    for m in WIDE:
        components['Wide.'+m] = (BASE/'wide'/(m+'.lean')).read_text(encoding='utf8')
    components['KernelWide.Labels'] = labels(data)
    return components


def root_source(i,data):
    j = i%81
    xs = list(selected(data,i))
    p = Proof(['KernelWide.Labels', 'Wide.MidRoot', f'KernelShort.Filter{j}'])
    p.lines = [s.replace('LocalBounds.Wide.Proof','LocalBounds.Wide.Mid.Proof') for s in p.lines]
    t = p.vector(xs,i,6)
    passes = p.leaves(t,6,i,2187,[hint(ys) for ys,_,_ in descend(xs,6,i,2187)])
    p.lines += [f'theorem checked{i} : Root {i} :=',
                f'  @root Kernel.Short.points Kernel.Short.slice{j} {i} {t} Kernel.Short.scanned',
                f'    Kernel.Short.eq{j} (by decide +kernel) {passes}']
    return p.source().replace('end LocalBounds.Wide.Proof','end LocalBounds.Wide.Mid.Proof')


def complete():
    p = Proof([f'KernelShort.Pass{i}' for i in range(ROOTS)])
    p.lines += ['theorem all_roots : Roots 0 2187 :=',
                '  '+join([f'(single checked{i})' for i in range(ROOTS)],'append'),
                'theorem certified : Covered short shortTable := covered all_roots']
    return p.source().replace('LocalBounds.Wide.Proof','LocalBounds.Wide.Mid.Proof')


def signature(input_hash):
    h = sha256(input_hash.encode())
    for name in ['middle.py', 'wide/generate.py']:
        h.update((BASE/name).read_bytes())
    for mod,src in foundation(list(points())).items():
        h.update(mod.encode()+b'\0'+src.encode())
    return h.hexdigest()


def source_path(mod):
    return TARGET/(mod.replace('.','/')+'.lean')


def current(key,mod):
    src = source_path(mod)
    obj = src.with_suffix('.olean')
    ok = src.with_suffix('.ok')
    if not (src.is_file() and obj.is_file() and ok.is_file()):
        return False
    return ok.read_text() == key+':'+sha256(src.read_bytes()).hexdigest()+':'+sha256(obj.read_bytes()).hexdigest()


def run(lean,env,jobs,rebuild,input_hash):
    key = signature(input_hash)
    print('Four-position search SHA-256', key, flush=True)
    data = list(points())
    start = time.monotonic()

    def build(mod, generate):
        if not rebuild and current(key,mod):
            return
        src = source_path(mod)
        src.parent.mkdir(parents=True, exist_ok=True)
        code = generate().encode()
        obj = src.with_suffix('.olean')
        src.write_bytes(code)
        cmd = [str(lean), '-j1', '-s65536', '-DwarningAsError=true',
               '-o', str(obj.relative_to(TARGET)), str(src.relative_to(TARGET))]
        r = subprocess.run(cmd, cwd=TARGET, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            raise RuntimeError(f'{mod} returned {r.returncode}\n{r.stdout[:2500]}')
        if src.read_bytes() != code:
            raise RuntimeError(f'changed source: {src}')
        src.with_suffix('.ok').write_text(key+':'+sha256(code).hexdigest()+':'+sha256(obj.read_bytes()).hexdigest())

    def part(i):
        build(f'KernelShort.Pass{i}', lambda: root_source(i,data))

    for m,src in foundation(data).items():
        build(m,lambda:src)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(part,i) for i in range(ROOTS)]
        try:
            for i,t in enumerate(as_completed(tasks),1):
                t.result()
                if i==1 or i%10==0 or i==ROOTS:
                    print(f'Pass {i}/{ROOTS}, elapsed {time.monotonic()-start:.1f}s', flush=True)
        except BaseException:
            for t in tasks:
                t.cancel()
            raise
    build('KernelShort.Complete',complete)
    if signature(input_hash)!=key:
        raise RuntimeError('Inputs changed during the run')
    print(f'Covered short shortTable, elapsed {time.monotonic()-start:.1f}s', flush=True)
