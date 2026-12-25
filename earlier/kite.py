"""Exact check of the lower bound for all convex kites. Standard Python 3.9+."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import gzip
import json

LIMIT = Fraction("0.25503818")

def require(ok, why):
    if not ok:
        raise ArithmeticError(why)

def arc(spec):
    # Directions of the outside links have half-angle parameters t and sign*t.
    sign, length, turn = spec
    l, t = Fraction(length), Fraction(turn)
    require(sign in (-1, 1) and 0 < l < Fraction(1,2), 'segment lengths')
    x, y = l*(1-t*t)/(1+t*t), l*2*t/(1+t*t)
    m = 1-2*l
    require(x*x+y*y == l*l and m+2*l == 1, 'unit arc')
    H = lcm(x.denominator,y.denominator,m.denominator)
    u,v,w = (int(s*H) for s in (x,y,m))
    return H, ((0,0),(u,v),(u+w,v),(2*u+w,(1+sign)*v))

def cycle(arcs,record):
    idx, codes = record
    require(0 <= idx < len(arcs) and len(codes) >= 3, 'cycle')
    H, P = arcs[idx]
    coefs = []
    for code in codes:
        require(type(code) is int and 0 <= code < 128, 'row code')
        e, r = divmod(code,64)
        i, r = divmod(r,16)
        j, k = divmod(r,4)
        xi, yi = P[i]
        xj, yj = P[j]
        xk, yk = P[k]
        coefs.append((2*xk-xi-xj,2*yk-yi-yj,xj-xi,yj-yi,1-2*e))
    return H,coefs

def test(data,A,B,D):
    # Lower left slopes A/D and B/D. Row vectors have denominator 2*A*D*H.
    H,coefs = data
    require(A >= B >= 0 and A > 0, 'slopes')
    da,db,aa,ab = D*A,D*B,A*A,A*B
    V = [(da*x + aa*v + s*(db*u + ab*y),
          -da*y + aa*u + s*(-db*v + ab*x)) for x,y,u,v,s in coefs]
    lhs = D*LIMIT.denominator
    rhs = LIMIT.numerator*(A+B+2)*(2*A*D*H)**2
    x,y = V[-1]
    for u,v in V:
        det = x*v-y*u
        require(det>0, 'angular order')
        require(det*det*lhs > rhs*((x-u)**2+(y-v)**2), 'chord bound')
        x,y = u,v
    return len(V)

def replay(cert):
    require(cert['limit']==str(LIMIT), 'bound')
    arcs = [arc(data) for data in cert['arcs']]
    data = [cycle(arcs,record) for record in cert['cycles']]
    tree = cert['tree']
    stack = [(0,0,0)]
    count = pruned = tests = depth = 0
    used = set()
    for entry in tree:
        require(stack and type(entry) is int, 'tree')
        A,B,d = stack.pop()
        depth = max(depth,d)
        if entry == -1:
            for i,j in ((1,1),(1,0),(0,1),(0,0)):
                stack.append((2*A+i,2*B+j,d+1))
            continue
        if d<3:
            require(entry==-2 and (B>A or 2*(A+B)*(8>>d)>11), 'coarse discard')
            pruned += 1
            continue
        D = 1 << (d-3)
        if entry == -2:
            # Half-open squares. An equilateral V forces .72 < a+b < 5.5.
            require(B>A or 50*(A+1)<18*D or 2*(A+B)>11*D, 'discard')
            pruned += 1
        else:
            require(0<=entry<len(data), 'missing cycle')
            tests += test(data[entry],A,B,D)
            used.add(cert['cycles'][entry][0])
            count += 1
    require(not stack and len(used)==len(arcs), 'incomplete replay')
    return len(arcs), count, pruned, depth, tests

def load():
    with gzip.open(Path(__file__).with_name('kites.json.gz'),'rt') as f:
        return json.load(f)

if __name__=='__main__':
    n,c,p,d,t = replay(load())
    print('PASS.',n,'three-link curves,',c,'tested squares,',p,'discarded squares.')
    print('Depth',d,'with',t,'exact chord tests.')
    print('Every universal convex kite has area greater than 0.25503818.')
