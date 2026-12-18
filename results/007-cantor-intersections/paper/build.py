#!/usr/bin/env python3
"""Build the paper PDF. ReportLab draws the vector artwork and page furniture.
pdfLaTeX sets equations, text and links. Only the requested PDF leaves the temporary tree.
"""
import argparse
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
ID = 'VII'
NAME = 'cantor-intersections'
RUNNING = 'Multiplicative translates of the 3-adic Cantor set'
W, H = A4
WIDTH = W - 132
INK, TEAL, MUTE, RULE, PALE, RUST = map(HexColor, (
    '#142E39','#00695E','#506A72','#B6CAC9','#E5F2EF','#AD4327'))


def text(c, x, y, value, size=9, color=INK, font='Helvetica', align='left'):
    c.setFont(font,size)
    c.setFillColor(color)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,value)


def line(c,x,y,u,v,color=RULE,thickness=.6):
    c.setLineWidth(thickness)
    c.setStrokeColor(color)
    c.line(x,y,u,v)


def furniture():
    c=Canvas('pages.pdf',pagesize=A4,invariant=1)
    for n in range(1,50):
        text(c,66,H-43,'PROBLEM 406     /     '+ID,8.6,TEAL,'Helvetica-Bold')
        text(c,W-66,H-43,RUNNING,9.25,MUTE,align='right')
        line(c,66,H-54,W-66,H-54)
        line(c,66,55,W-66,55)
        text(c,66,37,'RESULT VII',8.25,TEAL,'Helvetica-Bold')
        text(c,154,37,'18 December 2026',8.5,MUTE)
        text(c,W-66,36,str(n),10,INK,'Helvetica-Bold','right')
        c.showPage()
    c.save()


def artwork():
    c=Canvas('supports.pdf',pagesize=(WIDTH,132),invariant=1)
    text(c,0,120,'THREE CLEAN PRODUCTS',8.5,TEAL,'Helvetica-Bold')
    text(c,WIDTH,120,'Trit positions increase from left to right',9,MUTE,align='right')
    off=108
    dx=(WIDTH-off)/11
    for i in range(11):
        text(c,off+dx*(i+.5),99,str(i),9,MUTE,align='center')
    z=1+3**2+3**7
    for j,(label,m) in enumerate([('x',1),('4x',4),('28x',28)]):
        y=73-27*j
        text(c,0,y,label,10,INK,'Helvetica-Bold')
        text(c,off-14,y,format(z*m,','),10,MUTE,align='right')
        for i in range(11):
            trit=(m*z//3**i)%3
            if trit==2: raise ValueError('dirty example')
            x=off+dx*(i+.5)
            new=i not in (0,2,7)
            col=(RUST if new else TEAL) if trit else PALE
            c.setFillColor(col)
            c.roundRect(x-dx/2+1.3,y-6,dx-2.6,19,3.2,fill=1,stroke=0)
            text(c,x,y-.25,str(trit),10,HexColor('#ffffff') if trit else MUTE,
                 'Helvetica-Bold' if trit else 'Helvetica','center')
    line(c,0,2,WIDTH,2)
    c.showPage()
    c.save()
    c=Canvas('trees.pdf',pagesize=(WIDTH,132),invariant=1)
    for j,(name,leaves) in enumerate([('A chain of splits',[1,4,10,28]),
                                     ('Two splits at the same depth',[1,4,10,13])]):
        x0=WIDTH*j/2
        text(c,x0+5,119,name,10,TEAL,'Helvetica-Bold')
        # Draw the exact prefix partition for the indicated multipliers.
        groups=[leaves]
        centers={tuple(leaves):x0+WIDTH/4}
        levels=[1,2,3,4]
        ys=[104,82,60,38]
        ordered=sorted(leaves,key=lambda a:[(a//3**i)%3 for i in range(4)])
        slots={a:x0+28+49*i for i,a in enumerate(ordered)}
        for t,k in enumerate(levels[1:]):
            nxt=[]
            for group in groups:
                split={}
                for a in group: split.setdefault(a%3**k,[]).append(a)
                x=centers[tuple(group)]
                for sub in split.values():
                    u=sum(slots[a] for a in sub)/len(sub)
                    centers[tuple(sub)]=u
                    line(c,x,ys[t],u,ys[t+1],TEAL if len(group)>1 else RULE,1.3)
                    nxt.append(sub)
                if len(split)>1:
                    c.setFillColor(RUST)
                    c.circle(x,ys[t],3.5,fill=1,stroke=0)
            groups=nxt
        for a,x in slots.items():
            c.setFillColor(TEAL)
            c.circle(x,ys[-1],2.5,fill=1,stroke=0)
            text(c,x,19,str(a),10,INK,'Helvetica-Bold','center')
    line(c,WIDTH/2,14,WIDTH/2,125)
    line(c,0,4,WIDTH,4)
    c.showPage()
    c.save()


    c=Canvas('charge.pdf',pagesize=(WIDTH,119),invariant=1)
    text(c,0,107,'WHERE THE CREDIT OCCURS',8.5,TEAL,'Helvetica-Bold')
    text(c,WIDTH,107,'Digit positions increase to the right',9,MUTE,align='right')
    for index,(label,sites) in enumerate([
            ('Short delay',[(128,'j'),(212,'p'),(299,'i')]),
            ('Equal delay',[(212,'j = p'),(383,'i')]),
            ('Long delay',[(212,'p'),(269,'j'),(440,'i')])]):
        y=81-31*index
        text(c,0,y-3,label,9.5,INK,'Helvetica-Bold')
        line(c,100,y,WIDTH,y)
        line(c,sites[-1][0]-171,y,sites[-1][0],y,TEAL,1.6)
        for x,s in sites:
            col=RUST if 'p' in s else TEAL if s=='j' else INK
            c.setFillColor(col)
            c.circle(x,y,3.3,stroke=0,fill=1)
            text(c,x,y+6,s,9.7,col,'Helvetica-Bold','center')
    line(c,0,2,WIDTH,2)
    c.showPage()
    c.save()


    c=Canvas('carry.pdf',pagesize=(WIDTH,105),invariant=1)
    text(c,0,94,'CARRIES FOR EXTENDIBLE PREFIXES',8.5,TEAL,'Helvetica-Bold')
    text(c,WIDTH,94,'Pairs are ordered by multiplier, 4 then 256',9,MUTE,align='right')
    def head(x,y,towards=1):
        path=c.beginPath()
        path.moveTo(x,y)
        path.lineTo(x-5*towards,y+2.7)
        path.lineTo(x-5*towards,y-2.7)
        path.close()
        c.setFillColor(TEAL)
        c.drawPath(path,fill=1,stroke=0)
    labels=[(0,0),(1,85),(0,28),(0,9),(0,3),(0,1)]
    xs=[43+j*(WIDTH-70)/5 for j in range(6)]
    y=54
    for j,(a,b) in enumerate(labels):
        x=xs[j]
        c.setFillColor(TEAL if j==0 else PALE)
        c.roundRect(x-23,y-11,46,22,5,fill=1,stroke=0)
        text(c,x,y-3.3,'(%d, %d)'%(a,b),10,HexColor('#ffffff') if j==0 else INK,
             'Helvetica-Bold','center')
        if j:
            line(c,xs[j-1]+23,y,x-25,y,TEAL,1)
            head(x-24,y)
            text(c,(xs[j-1]+x)/2,y+5,'1' if j==1 else '0',10,RUST if j==1 else TEAL,
                 'Helvetica-Bold','center')
    c.setStrokeColor(TEAL)
    c.setLineWidth(1)
    c.bezier(20,49,-5,41,-5,67,17,59)
    head(19,59)
    text(c,8,72,'0',10,TEAL,'Helvetica-Bold','center')
    u,v=xs[-1],xs[0]
    c.bezier(u,42,u,21,u,17,u-27,17)
    line(c,u-27,17,v+17,17,TEAL,1)
    c.bezier(v+17,17,v,17,v,25,v,37)
    c.saveState()
    c.translate(v,42)
    c.rotate(90)
    head(0,0)
    c.restoreState()
    text(c,(u+v)/2,22,'0',10,TEAL,'Helvetica-Bold','center')
    line(c,0,2,WIDTH,2)
    c.showPage()
    c.save()


    c=Canvas('paired.pdf',pagesize=(WIDTH,96),invariant=1)
    text(c,0,83,'SLOPE TREE',8,TEAL,'Helvetica-Bold')
    text(c,225,83,'TWO CHILDREN OF AN INPUT FORK',8,TEAL,'Helvetica-Bold')
    line(c,203,3,203,92)
    for x,L,R in ((95,50,140),(50,26,74),(140,116,164)):
        y=71 if x==95 else 43
        for z in (L,R):
            line(c,x,y,z,y-28,TEAL,1.15)
        c.setFillColor(RUST)
        c.circle(x,y,3.1,stroke=0,fill=1)
    text(c,0,68,'r',10.5,MUTE,'Helvetica-Oblique')
    text(c,0,40,'l',10.5,MUTE,'Helvetica-Oblique')
    for x,label in zip((26,74,116,164),('f','h','g','d')):
        c.setFillColor(TEAL)
        c.circle(x,15,2.2,stroke=0,fill=1)
        text(c,x,2,label,10,INK,'Helvetica-Oblique','center')
    for y,label in ((58,'Left'),(27,'Right')):
        text(c,225,y-3,label,9.5,MUTE)
        line(c,260,y,454,y,RULE,1.2)
    line(c,260,27,260,58,TEAL,1.25)
    for x,label in ((260,'i'),(337,'i + s'),(438,'i + l')):
        text(c,x,5,label,9.25,INK,'Helvetica-Oblique','center')
    text(c,438,67,'live',9,TEAL,'Helvetica-Bold','center')
    c.setFillColor(TEAL)
    c.circle(438,58,4,stroke=0,fill=1)
    line(c,432,55,344,30,RUST,.85)
    line(c,333,23,341,31,RUST,1.8)
    line(c,333,31,341,23,RUST,1.8)
    text(c,325,32,'excluded',9,RUST,'Helvetica-Bold','right')
    c.showPage()
    c.save()

    c=Canvas('lags.pdf',pagesize=(WIDTH,96),invariant=1)
    text(c,0,85,'MIDDLE CASE',8,TEAL,'Helvetica-Bold')
    text(c,WIDTH,85,'Distances between observed bits, with r = 5 and k = 8',9,MUTE,align='right')
    for y in (10,51): line(c,105,y,445,y,RULE,1)
    for n,label in ((0,'y'),(5,'a'),(8,'c'),(10,'b')):
        x=105+34*n
        c.setFillColor(INK)
        c.circle(x,51,2.8,stroke=0,fill=1)
        text(c,x,60,label,10,INK,'Helvetica-BoldOblique','center')
    text(c,0,48,'Original pairs',9.5,MUTE)
    text(c,0,7,'Shifted pairs',9.5,MUTE)
    for n,label in ((0,'y'),(2,'q'),(3,'p')):
        x=105+34*n
        c.setFillColor(INK)
        c.circle(x,10,2.8,stroke=0,fill=1)
        text(c,x,19,label,10,INK,'Helvetica-BoldOblique','center')
    for y,l,r,label,col in ((51,5,8,'u = 3',TEAL),(51,8,10,'v = 2',RUST),
                             (10,0,2,'v = 2',RUST),(10,0,3,'u = 3',TEAL)):
        dy=22 if y==10 and r==3 else 0
        line(c,109+34*l,y+dy,101+34*r,y+dy,col,1.8)
        text(c,105+17*(l+r),y+dy+4,label,9,col,'Helvetica-Bold','center')
    text(c,445,18,'Increasing lag',8.5,MUTE,align='right')
    c.showPage()
    c.save()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=HERE/(NAME+'.pdf'))
    args=parser.parse_args()
    target=args.output.resolve()
    if target.suffix.lower() != '.pdf':
        raise ValueError('Please select a PDF destination')
    with tempfile.TemporaryDirectory(prefix='cantor-paper-') as tmp:
        saved=Path.cwd()
        try:
            os.chdir(tmp)
            for f in HERE.glob('*.tex'):
                shutil.copyfile(f, f.name)
            furniture()
            artwork()
            env=dict(os.environ, SOURCE_DATE_EPOCH='1797552000', FORCE_SOURCE_DATE='1', TZ='UTC')
            cmd=['pdflatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error','paper.tex']
            for _ in range(2):
                out=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                   env=env, encoding='utf-8',errors='replace')
                if out.returncode:
                    raise RuntimeError(out.stdout[-2200:])
            log=Path('paper.log').read_text(errors='replace')
            for msg in log.splitlines():
                if any(s in msg for s in ('Overfull','Warning:', 'Output written','Missing character:')):
                    print(msg)
            shutil.copyfile('paper.pdf',target)
        finally:
            os.chdir(saved)


if __name__ == '__main__':
    main()
