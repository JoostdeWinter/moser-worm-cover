"""Alternative replay using integer directions and all cyclic intervals."""
import gzip
import json
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

def demand(ok,reason):
    if not ok:
        raise ArithmeticError(reason)

def normalized(x,y,z):
    g = gcd(x,y,z)
    demand(x*x+y*y>0 and z>0,'nonzero vector')
    return x//g, y//g, z//g

def ray(t):
    f = Fraction(t)
    a,b = f.numerator, f.denominator
    return normalized(b*b-a*a, 2*a*b, a*a+b*b)

def product(u,v):
    a,b,c = u
    x,y,z = v
    return normalized(a*x-b*y, a*y+x*b, c*z)

def det(u,v):
    return u[0]*v[1]-u[1]*v[0]

def area_check(N,h):
    # Intersect the successive side lines and sum areas of triangles
    # on the edges with the origin as third vertex.
    verts=[]
    for i in range(len(N)):
        u,v=N[i-1],N[i]
        D=det(u,v)
        demand(D>0,'turn')
        a,b=h[i-1]*u[2],h[i]*v[2]
        verts.append(((a*v[1]-b*u[1])/D,(b*u[0]-a*v[0])/D))
    area=0
    for i,(r,t,d) in enumerate(N):
        x,y=verts[i]
        z,w=verts[(i+1)%5]
        length_over_norm=(r*(w-y)-t*(z-x))*d/(r*r+t*t)
        demand(length_over_norm>0 and all(r*xx+t*yy<=h[i]*d for xx,yy in verts),'shape')
        area+=h[i]*length_over_norm/2
    demand(any((x-u)**2+(y-v)**2>1 for x,y in verts for u,v in verts),'diameter')
    demand(0<area<Fraction('0.250954489537'),'area')
    return area

def name(v):
    return v if v[0] else ('plus' if v[1]<0 else 'top')

def key(v):
    return (v[0]<0,Fraction(v[1],v[0]))

def contact_list(path,subset,order):
    demand(all(type(e) is int and 0<=e<len(path) for e in subset),'index')
    labels={v for e in subset for v in path[e][0] if v[0]}
    labels.update(v for pair in order for v in pair if isinstance(v,tuple))
    return ['minus','plus','top']+sorted(labels,key=key)

def terminal(keys,path,order,subset,weights):
    n=len(keys)
    vectors=[(0,-1,1),(0,-1,1),(0,1,1)]+keys[3:]
    terms=[]
    rhs=0
    inequalities=[]
    for e in subset:
        rays,offset,other=path[e]
        inequalities.append((rays,rays,offset,1))
    for e in subset:
        rays,offset,other=path[e]
        for triple,h in other:
            inequalities.append((triple,rays,h,-1))
    for k,t in weights:
        demand(type(k) is type(t) is int and k>=0 and t>0,'weight')
        if k<n*n:
            i,j=divmod(k,n)
            demand(i!=j,'tautology')
            x,y,d=vectors[i]
            terms.extend(((i,t*x,t*y,d),(j,-t*x,-t*y,d)))
        elif k==n*n:
            terms.extend(((1,t,0,1),(0,-t,0,1)))
        else:
            (u,v,w),contacts,offset,sign=inequalities[k-n*n-1]
            denominator=w[2]*det(u,v)
            demand(denominator>0,'orientation')
            for vec,factor,point in zip((u,v,w),(det(v,w),det(w,u),det(u,v)),contacts):
                demand(factor>0,'normal cone')
                terms.append((keys.index(name(point)),sign*vec[0]*t*factor,
                              sign*vec[1]*t*factor,denominator))
            rhs+=sign*t*offset
    D=lcm(10**9,*(term[3] for term in terms))
    X,Y=[0]*n,[0]*n
    for i,x,y,d in terms:
        X[i]+=x*(D//d)
        Y[i]+=y*(D//d)
    demand(rhs>0 and sum(X)==sum(Y)==0,'balance')
    bound=(rhs*(D//10**9))**2
    pred=[0]*n
    def before(s,t):
        pred[t]|=1<<s
    for a,b in order:
        before(keys.index(a),keys.index(b))
    before(0,2)
    before(2,1)
    right=[]
    left=[]
    for j in range(3,n):
        if keys[j][0]>0:
            right.append(j)
            before(2,j)
        else:
            left.append(j)
            before(j,2)
    # Test every proper cyclic interval that is closed under the predecessor rules.
    ring=[0,1]+right+[2]+left
    double=ring+ring
    count=0
    for start in range(n):
        seen=required=x=y=0
        for j in double[start:start+n-1]:
            seen|=1<<j
            required|=pred[j]
            x+=X[j]
            y+=Y[j]
            if not required & ~seen:
                demand(x*x+y*y<bound,'large interval sum')
                count+=1
    return 1,count

def replay(cert):
    demand([cert[k] for k in ('a','b','c','d')]==['761/1000','13/50',517390000,463350000],'parameters')
    a,b=Fraction(cert['a']),Fraction(cert['b'])
    c,d=cert['c'],cert['d']
    demand(a>b>0 and c>d>0,'slopes')
    def axis(s,r):
        return s*r.denominator,r.numerator,r.denominator
    N=[axis(-1,a),axis(-1,-a),axis(1,-b),axis(1,b),(1,0,1)]
    h=[Fraction(v,10**9) for v in (0,0,c,d,c)]
    area=area_check([N[j] for j in (0,1,2,4,3)],h)
    def walk(node,path,order):
        if node[0]=='r':
            _,t,left,right,middle=node
            demand(type(t) is str,'rotation')
            M=ray(t)
            demand(M[0]**2+M[1]**2==M[2]**2,'not a rotation')
            p,q,u,v,w=[product(M,n) for n in N]
            j=walk(left,path+[((p,q,u),c,[])],order)
            k=walk(right,path+[((p,q,v),c,[])],order)
            l=walk(middle,path+[((p,q,w),d,[((p,q,u),c),((p,q,v),c)])],order)
            return tuple(map(sum,zip(j,k,l)))
        keys=contact_list(path,node[1],order)
        if node[0]=='l':
            _,ids,weights=node
            return terminal(keys,path,order,ids,weights)
        demand(node[0]=='o','node')
        _,_,i,j,left,right=node
        demand(0<=i<len(keys) and 0<=j<len(keys) and i!=j,'order')
        a=walk(left,path,order+[(keys[i],keys[j])])
        b=walk(right,path,order+[(keys[j],keys[i])])
        return a[0]+b[0],a[1]+b[1]
    return area,walk(cert['root'],[],[])

if __name__=='__main__':
    with gzip.open(Path(__file__).with_name('pentagon.json.gz'),'rt') as f:
        area,(leaves,intervals)=replay(json.load(f))
    print('PASS.',leaves,'leaves and',intervals,'cyclic intervals.')
    print('Area =',area)
