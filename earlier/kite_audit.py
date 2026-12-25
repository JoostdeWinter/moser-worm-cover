"""Second exact replay. Work on a single integer grid, using the original half-planes."""
from fractions import Fraction as F
from math import lcm
import gzip
import json
from pathlib import Path

def check(condition):
    if not condition:
        raise ValueError('invalid certificate')

def points(triple):
    sign,l,t = triple
    l,t = F(l), F(t)
    check(abs(sign)==1 and 0<2*l<1)
    x,y = F(0),F(0)
    pts = [(x,y)]
    for s,w in ((t,l),(0,1-2*l),(sign*t,l)):
        dx,dy = (w-w*s*s)/(1+s*s), (2*w*s)/(1+s*s)
        check(dx**2+dy**2==w**2)
        x,y = x+dx,y+dy
        pts.append((x,y))
    scale = lcm(*(c.denominator for p in pts for c in p))
    return scale,[(int(scale*x),int(scale*y)) for x,y in pts]

def verify(cert):
    limit = F(25503818,10**8)
    check(F(cert['limit'])==limit)
    P = [points(arc) for arc in cert['arcs']]
    cycles = []
    for j,codes in cert['cycles']:
        check(0<=j<len(P))
        H,pts=P[j]
        check(len(codes)>=3 and all(0<=k<128 for k in codes))
        cycles.append((H,[(1 if k<64 else -1, (k//16)%4,(k//4)%4,k%4) for k in codes],pts))
    it = iter(cert['tree'])
    # 30 binary refinements are sufficient for this file. The side lengths and
    # lower left coordinates are integers in units of 1/D on the entire tree.
    D = 2**27
    def visit(a,b,h):
        check(h>0)
        index=next(it)
        if index==-1:
            check(h%2==0)
            r=h//2
            return sum(visit(x,y,r) for x in (a,a+r) for y in (b,b+r))
        if index==-2:
            # Exclude only unordered boxes or boxes incompatible with the V.
            check(b>=a+h or 16*limit*(a+b+2*h)<3*D or 3*(a+b)>64*limit*D)
            return 0
        check(a>=b>=0 and a>0 and 0<=index<len(cycles))
        H,seq,pts = cycles[index]
        # n · R x = (n · x) cos(theta) + det(x,n) sin(theta).
        def dotdet(x,y):
            return [(x*u+y*v,u*y-v*x) for u,v in pts]
        p,q=dotdet(-D,-a),dotdet(-D,a)
        m={1:dotdet(D,b),-1:dotdet(D,-b)}
        rows=[]
        for s,i,j,k in seq:
            u,v=a+s*b,a-s*b
            check(u>=0 and v>=0 and u+v==2*a and -a*u+a*v+2*a*s*b==0)
            rows.append((u*p[i][0]+v*q[j][0]+2*a*m[s][k][0],
                         u*p[i][1]+v*q[j][1]+2*a*m[s][k][1]))
        # Intersections of adjacent row lines with right side 1, by Cramer's rule.
        C = limit.numerator*(a+b+2*h)*(2*a*D*H)**2
        B = limit.denominator*D
        for (u,v),(x,y) in zip(rows,rows[1:]+rows[:1]):
            det=u*y-x*v
            check(det>0 and ( (y-v)**2+(u-x)**2 )*C < det**2*B)
        return h*h
    area=visit(0,0,8*D)
    check(next(it,None) is None)
    return F(area,D*D)

if __name__=='__main__':
    with gzip.open(Path(__file__).with_name('kites.json.gz'),'rt') as f:
        result=verify(json.load(f))
    print('PASS. Lower bound 0.25503818 for convex kites. Total tested parameter area =',result)
