"""Plot the continuous two-slope star and the regular unit-cap sequence."""
from pathlib import Path
import csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
BLUE, RED, INK = '#125688', '#B44212', '#162634'
MUTED, GRID = '#4F6576', '#CED7DD'

def plot():
    with (HERE.parent/'validation/light_profile.csv').open() as f:
        data = [(float(r['r_R']),float(r['g'])) for r in csv.DictReader(f)]
    assert data[0]==(0,0) and data[-1][0]==1
    rings = [r+(1-g)*(s-r)/(h-g) for (r,g),(s,h) in zip(data,data[1:])
             if (g-1)*(h-1)<0]
    assert len(rings)==2 and abs(rings[0]-.7731)<.0002 and abs(rings[1]-.9610)<.0002
    pdf = Canvas(str(HERE/'figures/profiles.pdf'),pagesize=(254,151),
                 pageCompression=1,invariant=1)
    pdf.setAuthor('Jan Vorel')
    pdf.setTitle('Two interior circular null orbits outside the Schwarzschild compactness test')
    x=lambda r: 27+219*r
    y=lambda g: 25+95*g
    def line(x1,y1,x2,y2,stroke,w=.5):
        pdf.setStrokeColor(HexColor(stroke))
        pdf.setLineWidth(w)
        pdf.line(x1,y1,x2,y2)
    def label(xx,yy,s,ink=INK,size=7.6,align='left',bold=False):
        pdf.setFillColor(HexColor(ink))
        pdf.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        {'right':pdf.drawRightString,'center':pdf.drawCentredString,
         'left':pdf.drawString}[align](xx,yy,s)
    def curve(rows,color,thickness):
        path=pdf.beginPath()
        path.moveTo(x(rows[0][0]),y(rows[0][1]))
        for r,v in rows[1:]:
            path.lineTo(x(r),y(v))
        pdf.setLineWidth(thickness)
        pdf.setStrokeColor(HexColor(color))
        pdf.drawPath(path)
    for i in range(6):
        r=i/5
        line(x(r),y(0)-2,x(r),y(1.27),GRID,.35)
        label(x(r),14,format(r,'g'),align='center')
    for i in range(6):
        g=i/4
        line(25,y(g),x(1),y(g),GRID,.35)
        label(22,y(g)-2.5,format(g,'g'),align='right')
    for r in rings:
        pdf.setDash(1.6,1.8)
        line(x(r),y(0),x(r),y(1),RED,.62)
        pdf.setDash()
    for delta,col in [(1/3,'#ABBCCA'),(1/30,'#819BAD'),(1/300,'#4A6A7B')]:
        curve([(j/600,j*j/(j*j+360000*delta)) for j in range(601)],col,.75)
    for r0,g0,r1,g1 in [(0,0,0,1.27),(0,0,1,0),(1,0,1,1.27),(0,1.27,1,1.27)]:
        line(x(r0),y(g0),x(r1),y(g1),INK,.55)
    line(27,y(1),246,y(1),RED,.96)
    curve(data,BLUE,1.25)
    for r in rings:
        pdf.setFillColorRGB(1,1,1)
        pdf.setStrokeColor(HexColor(RED))
        pdf.setLineWidth(1)
        pdf.circle(x(r),y(1),2,stroke=1,fill=1)
    label(32,134,'Local clock slope g',INK,8.2,bold=True)
    label(32,124,'Circular light orbit at g = 1',RED,7.3)
    # Keep the legend between the lower family and the first orbit marker.
    pdf.setFillColorRGB(1,1,1)
    pdf.rect(x(.381),y(.038),x(.753)-x(.381),y(.276)-y(.038),fill=1,stroke=0)
    line(x(.396),y(.216),x(.46),y(.216),MUTED,.85)
    label(x(.48),y(.184),'Regular sequence',MUTED,7.35)
    line(x(.396),y(.107),x(.46),y(.107),BLUE,1.25)
    label(x(.48),y(.075),'Two-slope star',BLUE,7.6,bold=True)
    label(136,3,'Areal radius  r / R',INK,8.3,'center')
    pdf.showPage()
    pdf.save()

if __name__=='__main__':
    plot()
