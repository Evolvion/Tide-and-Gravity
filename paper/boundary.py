"""Tidal response versus peak lapse slope. No binary point is plotted as a star."""
import csv
import gzip
from math import log10
from pathlib import Path
from statistics import median

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from scipy.special import hyp2f1

LETTER=Path(__file__).resolve().parent
BLUE='#125688'
RED='#B44212'
INK='#1C2A35'
GRAY='#506678'
LINE='#C8D1D8'
FILL='#E6ECF0'

def bound(g):
    a=1+2*g-g*g
    alpha=2*a/(1+g)
    n=(1+g+((1+g)**2+16*a)**.5)/2
    r,s=n/alpha,(1+g)/alpha
    b,c=r+1.5-s,1+2*r-s
    w=g*g/(1+2*g)
    y=n+alpha*w*r*b/c*hyp2f1(r+1,b+1,c+1,w)/hyp2f1(r,b,c,w)
    e=4*(1+g)-y
    d=hyp2f1(1,3,6,2*g/(1+2*g))/(5*(1+2*g))
    return (1+2*g)**2*e/(15*g**5*(1-d*e))

def draw(destination):
    with gzip.open(LETTER.parent/'validation/results/peaks.csv.gz','rt') as f:
        rows=list(csv.DictReader(f))
    points=[(float(v['max_g']),float(v['Lambda'])) for v in rows]
    assert len(points)==1604 and len(set(v['eos'] for v in rows))==146
    assert min(y/bound(x) for x,y in points)>1.226
    assert sum(int(r['floor_above_surface']) for r in rows)==267
    assert round(median(float(r['g_floor_over_peak']) for r in rows),4)==.8639
    for v in rows:
        assert abs(bound(float(v['max_g']))/float(v['Lambda_star'])-1)<1e-11
    c=Canvas(str(destination),pagesize=(254,168),pageCompression=1,invariant=1)
    c.setTitle('A lower limit on the peak lapse slope')
    c.setAuthor('Jan Vorel')
    L,R,B,T=38,248,27,163
    X=lambda g: L+(R-L)*log10(g/.107)/log10(2/.107)
    Y=lambda v: B+(T-B)*log10(v/.18)/log10(20000/.18)
    def label(x,y,t,col=INK,size=7.6,align='left',bold=False):
        c.setFillColor(HexColor(col))
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,t)
    def line(x,y,u,v,col=INK,width=.55):
        c.setStrokeColor(HexColor(col));c.setLineWidth(width);c.line(x,y,u,v)
    series=[.107*(2/.107)**(j/490) for j in range(491)]
    curve=[(X(g),Y(bound(g))) for g in series]
    assert all(B<y<T for _,y in curve)
    p=c.beginPath();p.moveTo(L,B)
    for x,y in curve:p.lineTo(x,y)
    p.lineTo(R,B);p.close()
    c.setFillColor(HexColor(FILL));c.drawPath(p,fill=1,stroke=0)
    for val,t in ((1,'1'),(10,'10'),(100,'100'),(1000,'1,000'),(10000,'10,000')):
        line(L-2,Y(val),R,Y(val),LINE,.36)
        label(L-4,Y(val)-2.5,t,align='right')
    for g,t in ((.125,'0.125'),(.25,'0.25'),(.5,'0.5'),(1,'1'),(2,'2')):
        if g==1:
            c.saveState()
            c.setDash(2.2,2)
            line(X(g),B,X(g),130,'#687B85',.68)
            c.restoreState()
            line(X(g),B-2,X(g),B,INK,.5)
        else:
            line(X(g),B-2,X(g),T,LINE,.36)
        label(X(g),B-11,t,align='center')
    for x1,y1,x2,y2 in [(L,B,R,B),(L,B,L,T),(L,T,R,T),(R,B,R,T)]:
        line(x1,y1,x2,y2,INK,.57)
    c.setFillColor(HexColor(BLUE))
    for g,la in points:
        assert L<=X(g)<=R and B<=Y(la)<=T
        c.circle(X(g),Y(la),.61,stroke=0,fill=1)
    p=c.beginPath();p.moveTo(*curve[0])
    for xy in curve[1:]:p.lineTo(*xy)
    c.setLineWidth(1.05);c.setStrokeColor(HexColor(RED));c.drawPath(p)
    for g,t in ((.25,'388.88'),(.5,'25.97'),(1,'2.40')):
        x,y=X(g),Y(bound(g))
        c.setStrokeColor(HexColor(RED));c.setFillColorRGB(1,1,1)
        c.setLineWidth(1);c.circle(x,y,1.9,stroke=1,fill=1)
        label(x-5,y-3,t,RED,7.8,'right',True)
    label(51,49,'Excluded',GRAY,8.5,bold=True)
    label(51,39,'for regular fluids',GRAY,7.5)
    c.setFillColor(HexColor(BLUE));c.circle(157,152,1.45,stroke=0,fill=1)
    label(164,149.5,'1,604 stellar models',BLUE,8)
    line(151,139.5,162,139.5,RED,1.3)
    label(164,137,'Sharp lower limit',INK,8)
    label((L+R)/2,3.8,'Peak logarithmic lapse slope',INK,8.3,'center')
    c.saveState();c.translate(8,95);c.rotate(90)
    label(0,0,'Tidal deformability',INK,8.3,'center')
    c.restoreState()
    c.showPage();c.save()

if __name__=='__main__':draw(LETTER/'figures/boundary.pdf')
