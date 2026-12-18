"""Cross-check the recorded evidence, without Lean or a compiler.

This checks internal consistency. Only the full source build proves the theorem.
"""
from collections import Counter
from datetime import datetime
from hashlib import sha256
from pathlib import Path
import gzip, json, re

ROOT=Path(__file__).resolve().parent.parent
CERT=ROOT/'certificates'
ALLOWED={'propext','Classical.choice','Quot.sound'}

def require(ok,what):
    if not ok:
        raise ValueError(what)

def reports(file,commands):
    names=re.findall(r'^#print axioms ([\w.]+)$',(ROOT/'lean'/commands).read_text(),re.M)
    seen=[]
    for line in (CERT/file).read_text().splitlines():
        m=re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        require(m,line)
        deps=set((m.group(2) or '').split(', '))-{''}
        require(deps<=ALLOWED,line)
        seen.append(m.group(1))
    require(seen==names and len(seen)==len(set(names)),file)
    return len(names)

def graph():
    src={}
    for line in (CERT/'sources.sha256').read_text().splitlines():
        h,path=line.split('  ',1)
        name=path.removesuffix('.lean').replace('/','.')
        require(name not in src and re.fullmatch(r'[0-9a-f]{64}',h),line)
        src[name]=h
        if name.startswith('Ones.'):
            require(sha256((ROOT/'lean'/path).read_bytes()).hexdigest()==h,name)
    rec={}
    with gzip.open(CERT/'ledger.jsonl.gz','rt') as stream:
        for line in stream:
            row=json.loads(line)
            name=row['module']
            require(name not in rec and row['source']==src[name],name)
            require('version 4.28.0,' in row['lean'] and
                    '7e01a1bf5c70fc6167d49c345d3bf80596e9a79b' in row['lean'],name)
            require(row['options']==['-s131072','-j1','-DwarningAsError=true'],name)
            require(re.fullmatch(r'[0-9a-f]{64}',row['object']),name)
            start=datetime.fromisoformat(row['start'])
            end=datetime.fromisoformat(row['end'])
            require(end>=start and abs((end-start).total_seconds()-row['seconds'])<2,name)
            for key,value in row['inputs'].items():
                dep=key if '.' in key else 'Ones.'+key
                require(dep in rec and rec[dep]['object']==value, dep)
                require(datetime.fromisoformat(rec[dep]['end'])<=start,dep)
            rec[name]=row
    require(list(rec)==list(src) and len(rec)==6707,'source order or count')
    pending=['Ones.Main']
    reached=set()
    while pending:
        mod=pending.pop()
        if mod in reached:
            continue
        reached.add(mod)
        pending.extend(dep if '.' in dep else 'Ones.'+dep for dep in rec[mod]['inputs'])
    require(reached==set(rec),'unreachable module records')
    print('PASS 6707 recorded modules, dependency hashes, order and source index')

def coverage():
    trace=gzip.decompress((CERT/'traversal.txt.gz').read_bytes())
    counts=Counter(line[0] for line in trace.decode().splitlines() if re.fullmatch('[PABCDE] [0-9]+',line))
    expected={'fL':1458,'jL':1458,'fB':counts['B']-counts['C'],'fE':counts['E']}
    for k in 'PACD':
        expected['f'+k]=expected['j'+k]=counts[k]
    lines=(CERT/'reachable.txt').read_text().splitlines()
    got={key:int(n) for key,n in (line.split() for line in lines)}
    require(expected==got and len(lines)==len(got),'class counts')
    print('PASS 12 coverage dependency counts derived from the tree')

if __name__=='__main__':
    graph()
    coverage()
    counts=[reports(*pair) for pair in [('core-axioms.txt','AuditCore.lean'),
                                      ('axioms.txt','Audit.lean'),('bridge-axioms.txt','AuditBridge.lean')]]
    require(counts==[125,5,6],counts)
    print('PASS 136 recorded axiom reports matched their named roots and allowlist')
