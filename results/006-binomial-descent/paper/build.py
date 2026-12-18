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
ID = 'VI'
NAME = 'binomial-descent'
RUNNING = 'Binomial descent for powers of two'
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
        text(c,66,37,'RESULT VI',8.25,TEAL,'Helvetica-Bold')
        text(c,154,37,'18 December 2026',8.5,MUTE)
        text(c,W-66,36,str(n),10,INK,'Helvetica-Bold','right')
        c.showPage()
    c.save()


def artwork():
    """Two consecutive steps in the m = Q/4 certificate, read units first."""
    c = Canvas('walk.pdf', pagesize=(WIDTH, 112), invariant=1)
    states = (4096, 12288, 4096)
    for z, r, t in zip(states, (16384, 0), states[1:]):
        if z + 2*r != 3*t:
            raise ValueError('incorrect transition')
    text(c,0,99,'A COMPLETE RETURN',8.7,TEAL,'Helvetica-Bold')
    text(c,WIDTH,99,'Numerator 4,096     /     Denominator 16,384',9,MUTE,align='right')
    xs = [38, WIDTH/2, WIDTH-38]
    for i,x in enumerate(xs):
        c.setFillColor(PALE if i!=1 else HexColor('#EEF2F2'))
        c.roundRect(x-36,37,72,33,5,fill=1,stroke=0)
        text(c,x,49,format(states[i],','),12.4,TEAL if i!=1 else INK,'Helvetica-Bold','center')
        text(c,x,23,('Start','After one trit','Return')[i],9,MUTE,align='center')
    for i in (0,1):
        x,y=xs[i]+41,53.5
        end=xs[i+1]-41
        line(c,x,y,end-1,y,TEAL,1)
        tip=c.beginPath()
        tip.moveTo(end,y)
        tip.lineTo(end-6,y+3)
        tip.lineTo(end-6,y-3)
        tip.close()
        c.setFillColor(TEAL)
        c.drawPath(tip,stroke=0,fill=1)
        text(c,(x+end)/2,65,('Take 1','Skip 3')[i],9.4,INK,'Helvetica-Bold','center')
        text(c,(x+end)/2,36,('r = 16,384','r = 0')[i],9.1,TEAL,align='center')
    line(c,0,8,WIDTH,8)
    c.showPage()
    c.save()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=HERE/(NAME+'.pdf'))
    args=parser.parse_args()
    target=args.output.resolve()
    if target.suffix.lower() != '.pdf':
        raise ValueError('Please select a PDF destination')
    with tempfile.TemporaryDirectory(prefix='binomial-paper-') as tmp:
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
