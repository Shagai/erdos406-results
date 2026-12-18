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
ID = 'IV'
NAME = 'first-two'
RUNNING = 'The first ternary 2 in a family of powers of two'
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
        text(c,66,37,'RESULT IV',8.25,TEAL,'Helvetica-Bold')
        text(c,154,37,'18 December 2026',8.5,MUTE)
        text(c,W-66,36,str(n),10,INK,'Helvetica-Bold','right')
        c.showPage()
    c.save()


def artwork():
    c=Canvas('digits.pdf',pagesize=(WIDTH,82),invariant=1)
    n=3**20+3**23+3**29-1
    word=pow(2,n,3**49)
    digits=[]
    for _ in range(49):
        word,t=divmod(word,3)
        digits.append(t)
    if digits.index(2) != 48:
        raise ValueError('incorrect extremal word')
    text(c,0,70,'TRIT POSITION',8.35,MUTE,'Helvetica-Bold')
    text(c,WIDTH,70,'Units first',9,MUTE,align='right')
    pitch=WIDTH/49
    for q,d in enumerate(digits):
        x=(q+.5)*pitch
        if q%6 == 0:
            text(c,x,51,str(q),8.35,MUTE,align='center')
            line(c,x,48,x,44,RULE)
        c.setFillColor([HexColor('#F1F3F4'),PALE,RUST][d])
        c.rect(x-pitch*.46,25,pitch*.92,17,fill=1,stroke=0)
        text(c,x,30,str(d),9.1,[MUTE,TEAL,HexColor('#FFFFFF')][d],'Helvetica-Bold','center')
    line(c,0,21,48*pitch-.8,21,TEAL,.95)
    line(c,WIDTH-pitch/2,21,WIDTH-pitch/2,13,RUST,.85)
    line(c,WIDTH-pitch/2,13,WIDTH-17,13,RUST,.85)
    text(c,0,7,'Positions 0 through 47 contain only 0 and 1.',9.25,TEAL)
    text(c,WIDTH-22,9,'First 2',9.05,RUST,'Helvetica-Bold','right')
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
