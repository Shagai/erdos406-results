"""Build the vector diagram from the certified 84-trit quartet with ReportLab."""
from pathlib import Path
import csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

here = Path(__file__).resolve().parent
with (here.parent/'certificates'/'boundary.tsv').open() as f:
    item, = (row for row in csv.DictReader(f,delimiter='\t') if row['depth']=='84')
x = int(item['first_unit'])
steps = list(map(int,item['half_offsets'].split(',')))
power = 3**84
digits = [[((x+j*power)*pow(4,t,3*power)//power)%3 for t in steps] for j in range(3)]
if digits != [[0,1,2,0], [1,2,0,1], [2,0,1,2]]:
    raise ValueError('unexpected carry grid')
c = Canvas(str(here/'last_lift.pdf'),pagesize=(450,128),invariant=True)
c.setTitle('The last extension of the width-84 quartet')
c.setAuthor('Erdos 406 local bounds project')
ink,soft,teal,red = '#152E3A','#475E69','#00675C','#982D19'
def text(x, y, label, size, fill=ink, bold=False, center=False):
    c.setFillColor(HexColor(fill))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    (c.drawCentredString if center else c.drawString)(x, y, str(label))

text(3,115,'NEW DIGIT',8,soft,True)
text(238,115,'OFFSET IN THE ORIGINAL EXPONENT',8,soft,True,True)
for j,t in enumerate(steps):
    text(107+87*j,97,f'+{2*t:,}',10,ink,True,True)
for i,values in enumerate(digits):
    y = 69-25*i
    text(3,y+7,'Lift '+str(i),10,ink,True)
    for j,a in enumerate(values):
        x0 = 107+87*j
        c.setFillColor(HexColor('#FCE5DC' if a==2 else '#E9F4F1'))
        c.roundRect(x0-41,y,82,22,2,stroke=0,fill=1)
        text(x0,y+7,'2  (fails)' if a==2 else a,10,red if a==2 else teal,True,True)
text(3,3,'Each row adds the same digit to the four carries, modulo 3.',9,soft)
c.showPage()
c.save()
