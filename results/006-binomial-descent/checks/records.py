"""Emit a navigable index and check all twelve positive examples independently."""
import csv
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Do not run with -O')
sys.path.insert(0, str(Path(__file__).resolve().parent))
from table import parse, T, Q
from examples import picked


def main():
    source = T.read_text()
    rows = parse(source)
    content = source.splitlines()
    lines = [i for i,s in enumerate(content, 1)
             if s.startswith(('    .up ', '    .down ', '    .block '))]
    assert len(rows) == len(lines) == Q//2
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['m','complement','reduced_m','reduced_q','kind','table_line',
                     'batch_start','states','example_U','example_A','odd_divisor'])
    expected = {4096:4, 64:256, 192:256, 256:256, 576:256, 640:256,
                768:256, 832:256, 2089:16678912, 2263:16678912,
                5184:62975488, 606:2932837113856}
    for m,(kind,data) in rows.items():
        g = gcd(Q,m)
        start = 1+32*((m-1)//32)
        line = lines[m-1]
        assert content[line-1].startswith('    .'+kind+' ')
        assert content[line-3-(m-start)].startswith('private theorem part'+str(start)+' :')
        extra = ['', '', '']
        size = len(data)
        if kind == 'block':
            u, odd, dead, live = data
            assert expected.pop(m) == u
            choice,r = divmod(m*u,Q)
            assert r == 0 and 0 < choice < u and picked(u,choice)
            assert (odd == 1 and u in (4,256)) or (odd>1 and odd%2 and u%odd==0)
            size = len(dead)+len(live)
            extra = [u, choice, odd if odd>1 else '']
        else:
            assert m not in expected
        writer.writerow([m,Q-m,m//g,Q//g,kind,line,start,size,*extra])
    assert not expected


if __name__=='__main__':
    main()
