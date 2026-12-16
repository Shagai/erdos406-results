"""Build closed proofs of the long scan and of every depth-19 input list."""
from pathlib import Path

def join(items, head):
    if len(items)==1:
        return items[0]
    h=len(items)//2
    return f'({head} {join(items[:h],head)} {join(items[h:],head)})'

def good(x):
    while x:
        x,r=divmod(x,3)
        if r==2:
            return False
    return True

# Reflect exactly the append tree (including uneven final blocks).
def backwards(items):
    if len(items)==1:
        return items[0]
    h=len(items)//2
    return f'({backwards(items[h:])} ++ {backwards(items[:h])})'

def render():
    total=9565938
    pre = """
namespace LocalBounds.Kernel.Long
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768
"""
    files={'Basics':Path(__file__).with_name('LongInputs.lean').read_text(encoding='utf8')}
    def emit(name,imports,lines):
        imports = ['import KernelLong.'+n for n in imports]
        files[name]='\n'.join([*imports,pre,*lines,'','end LocalBounds.Kernel.Long',''])
    # The kernel independently checks the exact value of every produced segment.
    segments, blocks, points, parts=[],[],[],[]
    a=1
    for p in range(0,total,1000):
        n=min(1000,total-p)
        row=[]
        for t in range(p,p+n):
            if good(a%14348907):
                row.append((t,a))
            a=a*4%(3**57)
        segments.append((p,n,row[::-1]))
    for start in range(0,len(segments),20):
        part=segments[start:start+20]
        name='Slice'+str(start//20)
        parts.append(name)
        code=[]
        for p,n,rows in part:
            code += [f'def pts{p} : Points := {rows}',
                     f'theorem seg{p} : Segment {p} {n} pts{p} := by',
                     '  constructor','  decide +kernel','']
        partsum=sum(n for _,n,_ in part)
        joint=join([f'seg{p}' for p,_,_ in part],'append')
        concat=backwards([f'pts{p}' for p,_,_ in part])
        code += [f'def ps{start} : Points := {concat}',
                 f'theorem sl{start} : Segment {part[0][0]} {partsum} ps{start} :=',
                 '  '+joint]
        emit(name,['Basics'],code)
    code=[]
    for start in range(0,len(segments),300):
        sub=segments[start:start+300]
        positions=range(start,start+len(sub),20)
        blocks.append(start)
        points.append([z for _,_,row in reversed(sub) for z in row])
        code += [f'def block{start} : Points := '+backwards([f'ps{j}' for j in positions]),
                 f'theorem block{start}_eq : Segment {sub[0][0]} {sum(n for _,n,_ in sub)} block{start} :=',
                 '  '+join([f'sl{j}' for j in positions],'append'), '']
    code += ['def points : Points := '+backwards([f'block{j}' for j in blocks]),
             f'theorem scanned : Segment 0 {total} points :=',
             '  '+join([f'block{j}_eq' for j in blocks],'append')]
    emit('Inputs',parts,code)
    for i in range(81):
        code=[]
        for j,ps in zip(blocks,points):
            rows=[(p,a) for p,a in ps if good((a//14348907+i*a)%81)]
            nm=f'kept{i}_{j}'
            code += [f'def {nm} : Points := {rows}',
                     f'theorem select{i}_{j} : Selected {i} block{j} {nm} := by',
                     '  constructor','  decide +kernel','']
        code += [f'def root{i} : Points := '+backwards([f'kept{i}_{j}' for j in blocks]),
                 f'theorem root{i}_eq : Selected {i} points root{i} :=',
                 '  '+join([f'select{i}_{j}' for j in reversed(blocks)],'combine')]
        emit('Filter'+str(i),['Inputs'],code)
    def forward(items):
        if len(items)==1:
            return items[0]
        h=len(items)//2
        return f'({forward(items[:h])} ++ {forward(items[h:])})'
    code=['def pages : List Points := '+forward([f'[root{i}]' for i in range(81)]),
          'theorem selected : RootRange points 0 81 pages :=',
          '  '+join([f'(one root{i}_eq)' for i in range(81)], 'join'),
          '', 'theorem checked : Remaining pages ↔ check long longTable = true :=',
          '  remaining_iff scanned selected']
    emit('Complete',['Filter'+str(i) for i in range(81)],code)
    return files
