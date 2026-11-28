"""Draw the two indexed path modes in Figure 2 (ReportLab)."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import Color, black
out=Path(__file__).resolve().parents[1]/'01_manuscript/figures/cycle-modes.pdf'
c=Canvas(str(out),pagesize=(462,156),invariant=True)
c.setTitle('Two path modes in the ordinary cycle absorber')
def label(x,y,letter,sub):
    c.setFillColor(black)
    c.setFont('Times-Italic',12)
    c.drawString(x-5,y,letter)
    c.setFont('Times-Italic',8)
    c.drawString(x+3,y-2,sub)
for mode in (0,1):
    start=24+mode*233
    center=start+82.5
    y=70
    for j in range(3):
        cy=115 if (j+mode)%2 else 26
        a=start+55*j
        path=c.beginPath();path.moveTo(a,y);path.lineTo(a+55,y);path.lineTo(center,cy);path.close()
        c.setFillColor(Color(.88,.93,.96));c.setStrokeColor(black);c.drawPath(path,stroke=1,fill=1)
    c.setFillColor(black)
    for xx,cy,letter in [(center,115,'v'),(center,26,'h')]:
        c.circle(xx,cy,1.7,stroke=0,fill=1);label(xx,cy+(5 if cy>y else -14),letter,'i')
    for j,(letter,sub) in enumerate([('x','i'),('p','i'),('q','i'),('x','i+1')]):
        x=start+55*j
        c.circle(x,y,1.7,stroke=0,fill=1)
        label(x+(0 if j in [0,3] else 9),y+5,letter,sub)
    label(center,141,'D' if mode==0 else 'B','i')
c.showPage();c.save()

