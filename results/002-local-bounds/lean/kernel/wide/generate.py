"""Untrusted generator. The Lean files check all data, branch cuts and search hints."""
import subprocess

LONG = 4782969

def allowed(x):
    while x:
        x,r=divmod(x,3)
        if r == 2:
            return False
    return True

def get_points():
    out=[]
    a=1
    modulus=3**57
    for p in range(2*LONG):
        if allowed(a%14348907):
            out.append((p,a))
        a=a*4%modulus
    return sorted(out, key=lambda item: (item[0]%LONG,item[0]<LONG))

def select(points,i):
    for p,a in points:
        q=a//14348907+i*a
        if allowed(q%81):
            yield (p,(q//81)%(3**38),a%(3**38))

def child(xs,k):
    return [(p,(q+w*k)//3,w) for p,q,w in xs if (q+w*k)%3!=2]

def descend(xs,n,z,stride):
    if n==0:
        yield xs,z,stride
        return
    for k in range(3):
        yield from descend(child(xs,k),n-1,z+stride*k,stride*3)

def codes(generator,rows,n):
    inp=f'{n} {len(rows)}\n'+''.join(f'{p} {q} {w}\n' for p,q,w in rows)
    out=subprocess.check_output([str(generator)],input=inp,text=True).splitlines()
    if len(out)!=3**n:
        raise RuntimeError("wrong number of certificates")
    return out

def labels(points):
    keys=sorted(set(a%177147 for _,a in points))
    lines=['import Wide.Literal','namespace LocalBounds.Wide.Labels','noncomputable section']
    for v in keys:
        inv=pow(v,-1,177147)
        lines += [f'noncomputable def mask{v} : Masks := ⟨{inv}, bits% {inv}, 11, bits% {inv}, 5⟩']
    lines+=['end','end LocalBounds.Wide.Labels','']
    return '\n'.join(lines)

class Proof:
    def __init__(self,imports):
        self.lines=['import '+m for m in imports]+['',
                   'namespace LocalBounds.Wide.Proof',
                   'set_option autoImplicit false',
                   'set_option maxRecDepth 32768',
                   'set_option maxHeartbeats 100000000',
                   'noncomputable section','']
    def source(self):
        return '\n'.join(self.lines+['end','end LocalBounds.Wide.Proof',''])
    def vector(self,xs,z,n):
        name=f'v{n}_{z}'
        text=';'.join(f'{p},{q},{w}' for p,q,w in xs)
        self.lines += [f'noncomputable def {name} : Data := positions% "{text}"']
        return name
    def leaves(self,t,n,z,stride,cs):
        name=f'pass{n}_{z}'
        if n==3:
            cert=' '.join(cs)
            self.lines += [f'noncomputable def hints{z} : List Nat := certificates% "{cert}"',
                       f'theorem {name} : Handles {n} {z} {stride} {t} :=',
                       f'  @batch_sound {n} {z} {stride} {t} hints{z} (by decide +kernel)']
        else:
            step=3**(n-1)
            parts=[self.leaves(f'(split {t}).{key}',n-1,z+k*stride,stride*3,
                               cs[k*step:(k+1)*step]) for k,key in enumerate(['zero','one','two'])]
            self.lines += [f'theorem {name} : Handles {n} {z} {stride} {t} :=',
                       f'  @combine {n-1} {z} {stride} {t} '+ ' '.join(parts)]
        return name
    def combine(self,t,n,z,stride,parts):
        name=f'pass{n}_{z}'
        vs=' '.join(f'v{n-1}_{z+k*stride}' for k in range(3))
        self.lines += [f'theorem {name} : Handles {n} {z} {stride} {t} :=',
                       f'  @join {n-1} {z} {stride} {t} {vs} '+ ' '.join(parts)+' (by decide +kernel)']
        return name
    def prove(self,xs,n,z,stride,cs):
        t=self.vector(xs,z,n)
        if n==6:
            return self.leaves(t,n,z,stride,cs)
        step=3**(n-1)
        parts=[self.prove(child(xs,k),n-1,z+k*stride,stride*3,cs[k*step:(k+1)*step]) for k in range(3)]
        return self.combine(t,n,z,stride,parts)
def program(generator,rows,n,z,stride):
    p=Proof(['KernelWide.Labels','Wide.Bridge'])
    p.prove(rows,n,z,stride,codes(generator,rows,n))
    return p.source()

def block_name(i,j):
    return f'KernelWide.S{i}_{j}'

def initial(i,rows):
    p=Proof(['KernelWide.Labels','Wide.Bridge','KernelLong.Filter'+str(i)])
    t=p.vector(rows,i,12)
    p.lines += [f'theorem start{i} : matchesRoot {i} Kernel.Long.root{i} {t} = true := by decide +kernel']
    return p.source()

def finish_root(i,rows):
    p=Proof([f'KernelWide.Input{i}']+[block_name(i,j) for j in range(81)])
    def complete(xs,n,z,stride):
        if n==8:
            return f'pass{n}_{z}'
        t=p.vector(xs,z,n) if n<12 else f'v12_{i}'
        parts=[complete(child(xs,k),n-1,z+k*stride,stride*3) for k in range(3)]
        return p.combine(t,n,z,stride,parts)
    name=complete(rows,12,i,81)
    p.lines += [f'theorem checked{i} : Root {i} :=',
                f'  root Kernel.Long.scanned Kernel.Long.root{i}_eq start{i} {name}']
    return p.source()

def aggregate(lo,hi):
    p=Proof(['Wide.Collect']+[f'KernelWide.Root{i}' for i in range(lo,hi)])
    def joint(a,b):
        if b-a==1:
            return f'(single checked{a})'
        m=(a+b)//2
        return f'(append {joint(a,m)} {joint(m,b)})'
    p.lines += [f'theorem range{lo}_{hi} : Roots {lo} {hi-lo} :=', '  '+joint(lo,hi)]
    return p.source()
