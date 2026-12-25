"""Exact check of a rotation-only universal cover. Python 3.9 or later."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm, isqrt
from pathlib import Path
import gzip
import json

A,B = Q('761/1000'),Q('13/50')
C,D0 = 517390000,463350000
TARGET = Q('0.250954489537')
DEN = 10**9
DOWN, UP = (0,-1,1), (0,1,1)

def check(ok,why):
    if not ok:
        raise ValueError(why)

def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]

def pentagon():
    c,d = Q(C,DEN), Q(D0,DEN)
    check(A>B>0 and c>d>0,'parameters')
    Y=c/(A+B)
    Z=(c-d)/B
    check(0<Z<Y and 2*Y>1,'cut or diameter')
    V=[(0,0),(A*Y,-Y),(d,-Z),(d,Z),(A*Y,Y)]
    N=[(-1,A),(-1,-A),(1,-B),(1,B),(1,Q(0))]
    for (x,y),sides in zip(V,[(0,1),(1,2),(2,4),(4,3),(3,0)]):
        for j,((u,v),h) in enumerate(zip(N,[0,0,c,c,d])):
            check(x*u+y*v==h if j in sides else x*u+y*v<h,'vertex')
    area=sum(cross(V[i-1],V[i]) for i in range(5))/2
    check(area==c*c/(A+B)-(c-d)**2/B and 0<area<TARGET,'area')
    return N,area

def pack(x,y):
    d=lcm(x.denominator,y.denominator)
    return int(d*x),int(d*y),d

@lru_cache(maxsize=2)
def base(normals):
    # An escape is a positive combination of three support values.
    n=normals
    out=[]
    for k in (2,3,4):
        a,b = cross(n[1],n[k])/cross(n[0],n[1]), cross(n[k],n[0])/cross(n[0],n[1])
        check(a>0 and b>0, 'translation coefficients')
        check(all(a*n[0][j]+b*n[1][j]+n[k][j]==0 for j in (0,1)), 'balance')
        out.append([(i,w.numerator,w.denominator) for i,w in [(0,a),(1,b),(k,1)]])
    return [pack(x,y) for x,y in n],out

class Ray(tuple):
    # (x,y,d) in lowest terms, naming the vector (x/d,y/d).
    def __lt__(self,other):
        if (self[0]>0)!=(other[0]>0):
            return self[0]>0
        return cross(self,other)>0

def rows(t,n):
    check(type(t) is str, 'rotation parameter')
    normal,combinations = base(tuple(n))
    w=Q(t)
    a,b=w.numerator,w.denominator
    c,s,d=b*b-a*a,2*a*b,a*a+b*b
    check(c*c+s*s==d*d and d>0, 'proper rotation')
    rotated=[]
    for x,y,z in normal:
        X,Y,Z=c*x-s*y,c*y+s*x,d*z
        g=gcd(X,Y,Z)
        rotated.append(Ray((X//g,Y//g,Z//g)))
    def term(i,p,q):
        v=rotated[i]
        x,y,z=v
        return v,(p*x,p*y,q*z)
    E=[[term(*row) for row in group] for group in combinations]
    # The third child assumes the other two sides hold. Apply their upper
    # bounds at the contact maximizing the middle normal. Negate to get >=.
    extra=[]
    for group in E[:2]:
        extra.append((-C,[(contact_row[0],(-x,-y,d))
                   for contact_row,(_, (x,y,d)) in zip(E[2],group)]))
    return [(C,E[0],[]),(C,E[1],[]),(D0,E[2],extra)]

def labels(path,es,prior):
    check(es and all(type(e) is int and 0<=e<len(path) for e in es), 'unselected escape')
    used = {u for k in es for u,xy in path[k][1] if u[0]}
    used.update(u for pair in prior for u in pair if type(u)!=int)
    return [0,1,2]+sorted(used)

# Indices 0,1,2 stand for P-, P+, P0. Other labels are actual rational directions.
def direction(label):
    return (DOWN,DOWN,UP)[label] if type(label)==int else label

def contact(v):
    if v[0]:
        return v
    return 1 if v[1]<0 else 2

@lru_cache(maxsize=256)
def patterns(r,s):
    # For each of the four families, record a block [i,j) plus an optional
    # endpoint k. Membership always refers to the actual prefix.
    n = 3+r+s
    blocks = []
    membership = [0]*n
    def add(i,j,k=-1,complement=False):
        bit = 1 << len(blocks)
        blocks.append((i,j,k))
        for t in range(n):
            if (i<=t<j or t==k) != complement:
                membership[t] |= bit
    for i in range(3+r,n):
        for j in range(i+1,n+1):
            add(i,j)
    for i in range(3+r,n+1):
        add(i,n,0)
    for j in range(3,4+r):
        add(3,j,1,True)
    for i in range(3,3+r):
        for j in range(i+1,4+r):
            add(i,j,-1,True)
    return blocks,membership

@lru_cache(maxsize=1024)
def possible(r,s,order):
    blocks,contains = patterns(r,s)
    if not order:
        return blocks
    alive = (1<<len(blocks))-1
    for a,b in order:
        alive &= ~contains[b] | contains[a]
    result = []
    while alive:
        idx = alive.bit_length()-1
        result.append(blocks[idx])
        alive ^= (1<<idx)
    return result

def leaf(path,node,prior,relax=False):
    _,es,items = node
    ids = labels(path,es,prior)
    index = {v:i for i,v in enumerate(ids)}
    n = len(ids)
    terms = []
    equations = [path[e][:2] for e in es]
    equations.extend(row for e in es for row in path[e][2])
    rhs = strict = 0
    D = DEN
    for k,w in items:
        check(type(k) is type(w) is int and 0<=k<=n*n+len(equations) and w>0, 'index or weight')
        if k<n*n:
            i,j = divmod(k,n)
            check(i!=j, 'diagonal support row')
            x,y,d = direction(ids[i])
            terms.extend(((i,w*x,w*y,d),(j,-w*x,-w*y,d)))
            D = lcm(D,d)
        elif k==n*n:
            terms.extend(((0,-w,0,1),(1,w,0,1)))
        else:
            offset,eq = equations[k-n*n-1]
            rhs += w*offset
            if offset>0: strict += w
            for v,(x,y,d) in eq:
                terms.append((index[contact(v)],w*x,w*y,d))
                D = lcm(D,d)
    X,Y = [0]*n,[0]*n
    for i,x,y,d in terms:
        z = D//d
        X[i] += x*z
        Y[i] += y*z
    check(sum(X)==sum(Y)==0, 'zero total force')
    B = rhs*(D//DEN)
    order = () if relax else tuple((index[i],index[j]) for i,j in prior)
    r = sum(v[0]>0 for v in ids[3:])
    sx,sy = [0],[0]
    for x,y in zip(X,Y):
        sx.append(sx[-1]+x)
        sy.append(sy[-1]+y)
    largest = 0
    for i,j,k in possible(r,n-r-3,order):
        x,y = sx[j]-sx[i],sy[j]-sy[i]
        if k>=0:
            x += X[k]
            y += Y[k]
        largest = max(largest,x*x+y*y)
    check(B>0 and largest<B*B, 'insufficient bound')
    return (B-isqrt(largest)-1)*10**15//(D*strict)

def verify(proof):
    check([proof[k] for k in ('a','b','c','d')]==[str(A),str(B),C,D0],'shape')
    n,area=pentagon()
    stack = [(proof['root'],[],[])]
    counts = dict(r=0,o=0,l=0)
    margin = 10**15
    while stack:
        node,path,prior = stack.pop()
        kind = node[0]
        check(kind in counts, 'unknown node')
        counts[kind] += 1
        if kind=='r':
            _,t,u,v,w = node
            a,b,c = rows(t,n)
            stack.append((w,path+[c],prior))
            stack.append((v,path+[b],prior))
            stack.append((u,path+[a],prior))
        elif kind=='o':
            _,es,i,j,u,v = node
            ids = labels(path,es,prior)
            check(type(i) is type(j) is int and 0<=i<len(ids) and 0<=j<len(ids)
                  and i!=j, 'order comparison')
            stack.append((v,path,prior+[(ids[j],ids[i])]))
            stack.append((u,path,prior+[(ids[i],ids[j])]))
        else:
            margin = min(margin,leaf(path,node,prior))
    return area,counts,margin

def read():
    with gzip.open(Path(__file__).with_name('pentagon.json.gz'),'rt',encoding='utf-8') as f:
        return json.load(f)

if __name__=='__main__':
    area,counts,margin = verify(read())
    print('PASS.',counts['l'],'leaves,',counts['r'],'rotations,',counts['o'],'order comparisons.')
    print('Minimum normalized slack at least',margin,'times 10^-15.')
    print('Area =',area)
    print('C_13a <= area < 0.250954489537')
