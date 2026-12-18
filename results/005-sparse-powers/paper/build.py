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
ID = 'V'
NAME = 'sparse-powers'
RUNNING = 'Powers of two with few nonzero ternary digits'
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
    for n in range(1,25):
        text(c,66,H-43,'PROBLEM 406     /     '+ID,8.6,TEAL,'Helvetica-Bold')
        text(c,W-66,H-43,RUNNING,9.25,MUTE,align='right')
        line(c,66,H-54,W-66,H-54)
        line(c,66,55,W-66,55)
        text(c,66,37,'RESULT V',8.25,TEAL,'Helvetica-Bold')
        text(c,154,37,'18 December 2026',8.5,MUTE)
        text(c,W-66,36,str(n),10,INK,'Helvetica-Bold','right')
        c.showPage()
    c.save()


def artwork():
    c=Canvas('strips.pdf',pagesize=(WIDTH,122),invariant=1)
    edge=10
    G=(WIDTH-2*edge)/5
    h=.68*G
    center=edge+3*G
    line(c,edge,46,WIDTH-edge,46,MUTE,.8)
    for i in range(5):
        x=edge+i*G
        if i>=3:
            x+=G-h
        c.setFillColor(PALE)
        c.rect(x,46,h,33,fill=1,stroke=0)
        for p in (x,x+h):
            line(c,p,44,p,80,TEAL,.8)
        text(c,x+h/2,59,('L'+str(3-i) if i<3 else 'R'+str(i-2)),9.5,TEAL,'Helvetica-Bold','center')
    for i in (0,1,2):
        text(c,edge+(i+1)*G-(G-h)/2,59,'A',9,MUTE,'Helvetica-Oblique','center')
    for i in (3,4):
        text(c,edge+i*G+(G-h)/2,59,'A',9,MUTE,'Helvetica-Oblique','center')
    for x,y in ((edge,center),(center,WIDTH-edge)):
        line(c,x,96,y,96,MUTE,.6)
        for p in (x,y):
            line(c,p,93,p,99,MUTE,.6)
    text(c,(edge+center)/2,104,'3G to the left',9,INK,'Helvetica-Bold','center')
    text(c,(center+WIDTH-edge)/2,104,'2G to the right',9,INK,'Helvetica-Bold','center')
    c.setFillColor(RUST)
    c.circle(center,46,3.2,fill=1,stroke=0)
    text(c,center,30,'z',10,RUST,'Helvetica-BoldOblique','center')
    text(c,edge,9,'Each shaded strip has width h. Adjacent strips leave a gap of at least A.',9.25,MUTE)
    c.save()

    c=Canvas('bands.pdf',pagesize=(WIDTH,104),invariant=1)
    text(c,0,90,'DISTANCE BELOW EACH LEADING TRIT',8.5,MUTE,'Helvetica-Bold')
    text(c,WIDTH,90,'Schematic',9,MUTE,align='right')
    for y,t in [(56,'P'),(24,'Q')]:
        text(c,4,y-3,t,11,INK,'Helvetica-BoldOblique')
        line(c,27,y,WIDTH-7,y,RULE)
    for i in range(3):
        x=57+95*i
        c.setFillColor(PALE)
        c.rect(x,12,79,57,fill=1,stroke=0)
        for y in (56,24):
            line(c,x,y,x+79,y,TEAL,.5)
        text(c,x+39.5,73,'Band '+str(i+1),8.6,TEAL,'Helvetica-Bold','center')
    for x,y in [(28,56),(28,24),(439,24)]:
        c.setFillColor(RUST)
        c.circle(x,y,3.3,fill=1,stroke=0)
    for x,y in [(98,24),(182,56),(305,56)]:
        c.setFillColor(TEAL)
        c.circle(x,y,3.3,fill=1,stroke=0)
    text(c,28,1,'Tops',8.5,RUST,align='center')
    text(c,WIDTH-5,1,'Lowest trit of Q',8.5,RUST,align='right')
    c.save()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=HERE/(NAME+'.pdf'))
    args=parser.parse_args()
    target=args.output.resolve()
    if target.suffix.lower() != '.pdf':
        raise ValueError('Please select a PDF destination')
    with tempfile.TemporaryDirectory(prefix='digits-paper-') as tmp:
        saved=Path.cwd()
        try:
            os.chdir(tmp)
            for f in ('paper.tex','style.tex'):
                shutil.copyfile(HERE/f, f)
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
