#!/usr/bin/env python3
"""Direct type checks for the fourteen supplement statements and certificate controls."""
from pathlib import Path
import re,json

HERE=Path(__file__).resolve().parents[1]
CHANGES={
    'Maximum.sharp':('2*J-3','2*J-2'),
    'Readback.integers':('37618:ℝ','37617:ℝ'),
    'Readback.six':('118098','118099'),
    'Readback.sixPowers':('.card ≤ 6','.card ≤ 5'),
    'Readback.example28':('28*x','27*x'),
    'Readback.sixDimension':('6 ≤ S.card','7 ≤ S.card'),
    'Readback.ordinaryProduct':('≤ 2^m','≤ 2^(m+1)'),
    'Readback.largeInterval':('121400','121399'),
    'VIIInterval.separation':('158750992638','158750992639'),
    'VIIInterval.interval':('e+8','e+6'),
    'VIIInterval.natural':('m*2^(e+2)','m*2^(e+4)'),
    'VIIInterval.ordinary':('B+158750992638','B+158750992639'),
    'VIIInterval.achieved':('.card = 1','.card = 0'),
    'VIIInterval.boundary':('158750992638:ℕ','158750992639:ℕ'),
}


def trials(v,tmp,env,lean,public):
    v.require(set(public)==set(CHANGES),'incomplete additional controls')
    base=['import Maximum','import Readback','import SpacingResult',
          'open Finset TritCantor TritCantor.Blocks','open scoped Classical ENNReal',
          'set_option linter.unusedVariables false','set_option maxHeartbeats 0']
    def run(lines,fail=False):
        p=tmp/'TypeTests.lean'
        p.write_text('\n'.join(lines)+'\n')
        return v.call([*lean,'--root='+str(tmp),str(p)],env=env,expect_failure=fail)
    for changed in (False,True):
        lines=base.copy()
        for name,(old,new) in CHANGES.items():
            mod,k=name.split('.')
            filename='SpacingResult' if mod=='VIIInterval' else mod
            src=(HERE/'lean'/(filename+'.lean')).read_text()
            declaration=src.split('\ntheorem '+k+' ',1)[1]
            header=re.split(r' :=(?: by)?\n',declaration,maxsplit=1)[0]
            binders,sep,body=(' '+header).partition(' :\n')
            v.require(sep and body,k)
            typ=('∀ '+binders.strip()+', ' if binders.strip() else '')+body
            typ=' '.join(typ.replace('\n     T.card','; T.card').split())
            v.require(typ.count(old)==1,(name,old,typ))
            if changed:
                typ=typ.replace(old,new)
            lines.append('example : '+typ+' := '+name)
        output=run(lines,changed)
        if changed:
            errors=re.findall(r'TypeTests\.lean:(\d+):\d+: error(?:\([^)]*\))?:\s*([^\n]*)',output)
            v.require(sorted(int(i) for i,_ in errors)==list(range(len(base)+1,len(lines)+1)) and
                      all('type mismatch' in s.lower() for i,s in errors),output[:2000])
        else:
            v.require(not output.strip(),output)
    # A real minimizing pair passes at the certified half-gap.
    # Test the larger gap, an invalid prefix, a duplicate, and a missing prefix.
    tests=['check 38 79375496319 (3^38) 0 [641713630417857657,641713709793353976] = true',
           'check 38 79375496320 (3^38) 0 [641713630417857657,641713709793353976] = false',
           'check 38 79375496319 (3^38) 0 [1] = false',
           'check 38 79375496319 (3^38) 0 [0,0] = false',
           'total 33 33 ≠ 6557']
    output=run([*base,'open TritCantor.Spacing',*['example : '+s+' := by decide' for s in tests]])
    v.require(not output.strip(),output)
    print('PASS 14 original types, 14 rejected changes and 5 spacing controls')
    return json.dumps(dict(matches=len(CHANGES),mutations=[dict(theorem=k,original=a,replacement=b,
        altered='type mismatch') for k,(a,b) in CHANGES.items()],kernel_tests=tests),
        indent=2,ensure_ascii=False)+'\n'


from hashlib import sha256
A=HERE/"checks"
TYPES='5392cd24f2b2d9cb35b077422989d61c1789a7f9e508262063f4711c96e98396'
EDITS=[('B+N','B+N+1'),('e+8','e+9'),('N+158750992637','N+158750992636'),
       ('/158750992638','/158750992639'),('(N+1)/2','N/2'),
       ('228391397608','228391397607'),('min (','max ('),('0 < N','0 ≤ N')]


def need(ok,msg):
    if not ok:
        raise ValueError(str(msg)[:800])


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def bound_tests(v,env,tmp,lean):
    base=['import CombinedBound','open Finset TritCantor','open scoped Classical',
          'set_option linter.unusedVariables false']
    probes=[]
    header=A/'combined-statements.txt'
    need(digest(header)==TYPES,'original statements')
    for group in header.read_text().strip().split('\n\n'):
        _,name,header=group.split(' ',2)
        binders,body=header.split(' :\n')
        target=' '.join(('∀ '+binders+', '+body).split())
        for a,b in EDITS:
            need(target.count(a)==1,(target,a))
            probes.append((name,target,a,b))
    p=tmp/'Types.lean'
    for flag in [False,True]:
        lines=base[:]
        for k,target,a,b in probes:
            typ=target.replace(a,b) if flag else target
            lines.append(f'example : {typ} := CombinedBound.{k}')
        p.write_text('\n'.join(lines)+'\n')
        log=v.call([*lean,'--root='+str(tmp),str(p)],env=env,expect_failure=flag)
        if flag:
            errors=re.findall(r'Types\.lean:(\d+):\d+: error(?:\([^)]*\))?:\s*([^\n]*)',log)
            need(sorted(int(i) for i,_ in errors)==list(range(len(base)+1,len(lines)+1)) and
                 all('type mismatch' in msg.lower() for _,msg in errors),log)
        else:
            need(not log.strip(),log)
    return [dict(name=k,changed=a,replacement=b,rejected='type mismatch') for k,t,a,b in probes]


STRICT_CHANGES={
    'Boundary.cannot':[('158750992638','158750992639'),('2*3^41','2*3^40'),
                       ('e+d+8','e+d+9'),('x ≠ 0','x = 0')],
    'Strict.gap':[('158750993124','158750993125'),('e < f','e ≤ f')],
    'Strict.interval':[('B+158750993124','B+158750993125'),('e+2','e+3')],
    'Strict.digits':[('B+158750993124','B+158750993125'),('e+8','e+7'),('≤ 1','≤ 0')]}


def strict_tests(v,env,tmp,lean):
    base=['import Strict','open Finset TritCantor','open scoped Classical',
          'set_option linter.unusedVariables false']
    controls=[]
    for name,changes in STRICT_CHANGES.items():
        mod,n=name.split('.')
        s=(HERE/'lean'/(mod+'.lean')).read_text().split('\ntheorem '+n+' ',1)[1].split(' := by\n',1)[0]
        binders,body=s.split(' :\n',1)
        typ=' '.join(('∀ '+binders+', '+body).split())
        for a,b in changes:
            need(typ.count(a)==1,(name,a))
            controls.append((name,typ,a,b))
    p=tmp/'BoundaryTypes.lean'
    for flag in [False,True]:
        lines=base[:]
        for name,typ,a,b in controls:
            lines.append('example : '+(typ.replace(a,b) if flag else typ)+' := '+name)
        p.write_text('\n'.join(lines)+'\n')
        log=v.call([*lean,'--root='+str(tmp),str(p)],env=env,expect_failure=flag)
        if flag:
            errors=re.findall(r'BoundaryTypes\.lean:(\d+):\d+: error(?:\([^)]*\))?:\s*([^\n]*)',log)
            need(sorted(int(i) for i,_ in errors)==list(range(len(base)+1,len(lines)+1)) and
                all('type mismatch' in msg.lower() for _,msg in errors),log)
        else:
            need(not log.strip(),log)
    return [dict(name=k,changed=a,replacement=b,rejected='type mismatch') for k,t,a,b in controls]
