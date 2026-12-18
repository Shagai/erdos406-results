#!/usr/bin/env python3
"""Make the reading guide. Requires ReportLab and the named macOS fonts.
The numerical examples are recomputed here separately from the sealed verifier.
"""
from pathlib import Path
from decimal import Decimal as D, getcontext
from hashlib import sha256
import sys, json
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]


def certificate(path):
    return json.loads((ROOT/'certificates'/path).read_text())

getcontext().prec = 60
W, H = A4
L, R = 53, W-53
A, B, G, K = 'Arial', 'Arial Bold', 'Georgia', 'Georgia Bold'
INK, TEAL, RUST, MUTED, PALE, GRID, WHITE, LIGHT = map(HexColor, (
    '#142E39', '#00695E', '#A43A22', '#445E67', '#E6F2EF', '#B6CAC9', '#FFFFFF', '#F1F5F4'))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def rate(j):
    low, high = D(2).sqrt(), D(2)
    for _ in range(185):
        t = (low+high)/2
        if (t*t-2)*t**(2*j-3) < 1:
            low = t
        else:
            high = t
    return high


def trits(k):
    if not k:
        return '0'
    t = ''
    while k:
        k, a = divmod(k, 3)
        t = str(a)+t
    return t


def prepare():
    global c
    for name in (A,B,G,K):
        metrics.registerFont(TTFont(name, str(Path('/System/Library/Fonts/Supplemental')/(name+'.ttf'))))
    require(len(sys.argv) == 2, 'supply a new PDF output path')
    dst = Path(sys.argv[1])
    require(not dst.exists(), 'choose a fresh destination')
    c = Canvas(str(dst), pagesize=A4, pageCompression=1, invariant=1, lang='en')
    c.setTitle('How to read Submission VII | Clean ternary digits')
    c.setAuthor('OpenAI Codex | Research directed by Jorge Camarero Vera')
    c.setSubject('Erdős problem 406. Geometric maxima and simultaneous clean powers of two.')


def text(x, y, s, size=11, font=A, col=INK, align='left'):
    s = str(s)
    width = metrics.stringWidth(s,font,size)
    dx = {'left':0, 'center':width/2, 'right':width}[align]
    require(x-dx >= L-2 and x-dx+width <= R+2, (x,y,width,s))
    require(all(ord(ch) in metrics.getFont(font).face.charWidths for ch in s),s)
    c.setFillColor(col)
    c.setFont(font,size)
    c.drawString(x-dx,H-y,s)


def wrap(y, s, size=11.6, font=A, col=INK, lead=16.3, left=L, right=R, until=None):
    lines = ['']
    for word in s.split():
        trial = (lines[-1]+' '+word).strip()
        if metrics.stringWidth(trial,font,size) <= right-left:
            lines[-1] = trial
        else:
            lines.append(word)
    for row in lines:
        text(left,y,row,size,font,col)
        y += lead
    require(until is None or y-lead <= until,(y-lead,until,s))
    return y


def line(x,y,u,v,col=GRID,w=.7):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.line(x,H-y,u,H-v)


def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,H-y-h,w,h,fill=1,stroke=0)


def dot(x,y,r,col):
    c.setFillColor(col)
    c.circle(x,H-y,r,fill=1,stroke=0)


def frame(n, subject, title, refs):
    dest = 'page'+str(n)
    c.bookmarkPage(dest)
    c.addOutlineEntry(title,dest)
    text(L,43,'ERDŐS   /   406      +      SUBMISSION VII',9.2,B,TEAL)
    text(R,43,subject.upper(),9.2,B,MUTED,'right')
    line(L,55,R,55)
    text(L,98,title,25,K)
    line(L,786,R,786)
    text(L,804,'READING GUIDE',8.5,B,TEAL)
    text(L+92,804,refs,9,A,MUTED)
    text(R,804,str(n)+'    /    3',9,B,INK,'right')


def sub(y, title):
    text(L,y,title,15,K)


def note(y, h, label, msg):
    rect(L,y,R-L,h,PALE)
    rect(L,y,3,h,TEAL)
    text(L+16,y+21,label,9.2,B,TEAL)
    wrap(y+41,msg,11.4,A,INK,15.3,L+16,R-15,y+h-10)


def page1():
    frame(1,'The result','How many inputs can pass every test?', 'Jorge Camarero Vera     /     18 December 2026     /     Paper pp. 1–5')
    wrap(132,'A 3-adic integer can have an endless string of base-three digits, or trits, extending to the left. It is clean if every trit is 0 or 1. Each test multiplies an input x by a slope, adds a fixed offset and asks whether the result is clean.',12.3,G,INK,18.2,until=192)
    sub(222,'The answer for two through six tests')
    wrap(247,'The slopes are distinct 3-adic numbers congruent to 1 modulo 3. Any 3-adic offsets are allowed. The dots show the largest Hausdorff dimension possible for each number of tests. Every maximum in the table can already be reached with zero offsets.',until=285)
    vals = [rate(j).ln()/D(3).ln() for j in range(2,7)]
    labels = [format(b,'.9f') for b in vals]
    require(labels==['0.438017879','0.376850634','0.347934471','0.332743616','0.324564761'],labels)
    families=['1, 4','1, 4, 28','1, 4, 10, 13','1, 4, 28, 244, 2188','1, 4, 28, 244, 2188, 19684']
    x0,x1 = 104,269
    pos=lambda b: x0+(float(b)-.30)/.15*(x1-x0)
    for u,label in [(L,'TESTS'),(285,'MAXIMUM'),(373,'ONE ATTAINING FAMILY')]:
        text(u,317,label,8.7,B,TEAL)
    text(x0,317,'DIMENSION',8.7,B,TEAL)
    line(L,328,R,328)
    for j in range(4):
        value=.30+j*.05
        x=pos(value)
        line(x,333,x,494,LIGHT,1.6)
        text(x,512,format(value,'.2f'),8.8,A,MUTED,'center')
    for k,(val,lab,fam) in enumerate(zip(vals,labels,families)):
        y=348+33.5*k
        known = not k
        col= MUTED if known else TEAL
        text(L+12,y+4,k+2,12.5,B,col,'center')
        line(x0,y,pos(val),y,GRID,2.2)
        dot(pos(val),y,4.8,col)
        text(285,y+4,lab,11.8,B,col)
        text(373,y+4,fam,10.6,A)
    text(L,536,'The two-test benchmark was known. Numbers are rounded to nine decimal places.',10,A,MUTED)
    sub(577,'What the number measures')
    wrap(602,'Imagine revealing the ternary digits one at a time, starting with the units digit. One more digit makes the scale three times finer. For the families attaining these maxima, a dimension d corresponds to an exponential growth factor of 3 to the power d. Six tests allow a maximum rate of about 1.4284 per digit. With just the test on x itself, each digit has two choices.',until=669)
    note(685,86,'WHAT IS SHARP HERE','Two arguments meet at the same value. One bounds every eligible family of tests. The other constructs a family attaining that bound. The examples use general multipliers. Sharpness for powers of two remains open here.')
    c.showPage()

def page2():
    frame(2,'An example','Four tests you can check by hand', 'Paper pp. 26–30     /     Lean statements shortExample and fourBound')
    wrap(133,'Ask for clean digits in x, 4x, 10x and 13x. Multiplying a number by 3 shifts all its digits by one place. So 4x adds one shifted copy to x, and 10x adds a copy shifted by two places. The last test adds both copies.',12.3,G,INK,18.2,until=194)
    text(L,220,'TAKE x = 1 + 3³ + 3⁷ = 2,215',10,K,TEAL)
    text(R,220,'Units on the left. Orange marks shifted ones.',10,A,MUTED,'right')
    Y=266
    start=167
    step=(R-start)/10
    x=1+3**3+3**7
    for i in range(10):
        text(start+(i+.5)*step,Y-19,i,9.4,B,MUTED,'center')
    text(L,Y-19,'Trit position',9.4,B,MUTED)
    for a,(row,m) in enumerate(zip(('x','4x','10x','13x'),(1,4,10,13))):
        y=Y+31*a
        text(L,y+4,row,12,K)
        text(start-12,y+4,format(m*x,','),11,A,MUTED,'right')
        require(len(trits(m*x))<=10 and '2' not in trits(m*x),m)
        for i in range(10):
            t=(m*x//3**i)%3
            color=(TEAL if (x//3**i)%3 else RUST) if t else LIGHT
            rect(start+i*step+1,y-12,step-2,24,color)
            text(start+(i+.5)*step,y+4,t,11.5,B if t else A,WHITE if t else MUTED,'center')
    line(L,391,R,391)
    sub(425,'Spacing gives an exact count')
    wrap(451,'For 4x and 10x to be clean, two ones in x cannot sit one or two places apart. Otherwise a digit becomes 2. If every pair is at least three places apart, even the three copies in 13x fit together. No two ones land in the same place.',until=506)
    wrap(521,'For a string of n digits, with n at least 3, read from the units end. It begins with 0 or with 100. That leaves n − 1 or n − 3 positions to fill. Add the two previous counts at those lengths to get the next one. For example, 129 = 88 + 41.',until=566)
    # A separate exhaustive enumeration of binary inputs checks every term.
    seq=[1,2,3]
    for n in range(3,13):
        seq.append(seq[-1]+seq[-3])
    for n in range(13):
        count=sum(all('2' not in trits(m*int(format(w,'b'),3)) for m in (4,10,13))
                  for w in range(2**n))
        require(count==seq[n],(count,n))
    require(seq[12]==129 and abs(rate(4)**3-rate(4)**2-1)<D('1e-50'),seq)
    for k,t in enumerate(('Digits','Survivors')):
        y=595+k*25
        rect(L,y-16,R-L,23,PALE if k else LIGHT)
        text(L+8,y,t,10.5,B,TEAL if k else MUTED)
        for i in range(13):
            text(L+95+(R-L-115)*i/12,y,(seq[i] if k else i),10.6,B if k else A,INK,'center')
    text(L,650,'Of the 4,096 binary choices for twelve trits, exactly 129 pass all four tests.',11.6,B,INK)
    note(682,89,'WHY THE UPPER BOUND IS HARDER','Other slopes and offsets can cause carries. The proof tracks where a digit can still split into two choices. When two slope pairs first differ at the same depth, a future split on one side of a fork can rule out a split on the other side.')
    c.showPage()


def page3():
    frame(3,'The link to problem 406','How often can a pattern start?', 'Paper pp. 31–33 and 44–49     /     Lean statements Strict.digits and sixResidues')
    wrap(133,'Choose a finite set of nonnegative shifts that includes zero. A start is an exponent e for which every shifted power of two has clean ternary digits. We count starts in an interval. The shifted exponents may fall outside it.',12.3,G,INK,18.2,until=195)
    sub(227,'A gap of at least 158,750,993,124 exponents')
    wrap(252,'Shifts 0, 2 and 8 work at e = 0. The powers are 1, 4 and 256. At 39 digits, 6,558 extendible prefixes give a minimum gap of 158,750,992,638. Testing both starts together for 42 digits rules out equality. Gaps are multiples of 486, so we can add 486.',until=306)
    require([trits(2**n) for n in (0,2,8)]==['1','11','100111'],'triple')
    other=certificate('independent.json')
    require(other['words']==6558 and other['minimum_gap']==158750992638,'spacing')
    check=json.loads((ROOT/'certificates/products.json').read_text())
    require(check['shared_counts_by_length'][-2:]==[1,0] and other['minimum_gap']%486==0 and
            other['minimum_gap']+486==check['lower_bound_with_divisibility']==158750993124,'strict')
    sub(340,'Six distinct classes modulo 54')
    wrap(366,'Here is a weaker test that you can do before checking all the digits. Keep only the four lowest ternary digits. As e runs from 0 to 53, eight exponents pass. Then the list repeats because powers of two have period 54 modulo 81.',until=415)
    hits=[e for e in range(54) if '2' not in trits(pow(2,e,81))]
    res=certificate('residues.json')
    require(hits==res['periods'][3]['hits'] and len(hits)==8 and
        all(pow(2,i,81)!=1 for i in range(1,54)) and pow(2,54,81)==1,hits)
    sel=[0,2,8,18,20,24]
    require([e for e in range(54) if all((e+s)%54 in hits for s in sel)]==[0],sel)
    text(L,447,'Exponent mod 54',10,B,MUTED)
    text(L,475,'Four low trits',10,B,MUTED)
    for k,h in enumerate(hits):
        dx=(R-L-109)/8
        x=L+109+dx*k
        rect(x+1,429,dx-2,26,TEAL if h in sel else LIGHT)
        text(x+dx/2,447,h,12,B,WHITE if h in sel else MUTED,'center')
        text(x+dx/2,475,trits(pow(2,h,81)).zfill(4),10.6,A,INK,'center')
    text(L,502,'The six highlighted shifts pass this short test at e = 0. Here the units digit is on the right.',10.2,A,MUTED)
    require(trits(2**18)=='111022121001','18')
    wrap(530,'At shift 18 the power 262,144 is 111022121001 in base three. The last four digits are clean. The higher digits include a 2, so this pattern fails at e = 0.',until=552)
    wrap(588,'Group starts and shifts by their remainders modulo 54. The proof assigns each pair of remainders a distinct slot among the eight above. Two start classes with six shift classes would need twelve slots. Five shift classes already force at most one start class. A sixth improves the count within it.',until=652)
    require(2*3**30==411782264189298 and D(121400)<8*rate(6)**27<D(121401),'example')
    note(671,100,'THE RESULT FOR ORDINARY POWERS','Fix any pattern occupying at least six classes modulo 54. In every interval of 411,782,264,189,298 consecutive nonnegative exponents, at most 121,400 starts pass all digits. Individual clean exponents could still be infinitely numerous and too far apart to repeat any one fixed pattern.')
    c.showPage()


if __name__=='__main__':
    prepare()
    page1()
    page2()
    page3()
    c.save()
    print(sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
