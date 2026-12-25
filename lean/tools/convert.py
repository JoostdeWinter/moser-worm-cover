"""Turn a proof (the JSON format of moser-worm-cover, or the older nested form)
into the integer form that the Lean checker reads.
Usage: python3 convert.py proof.json[.xz|.gz] directory [files] [cases per part]"""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import json, gzip, lzma, os, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
import verify as V   # the checker of this repository
sys.setrecursionlimit(10000)

def load(name):
    op = gzip.open if name.endswith('gz') else lzma.open if name.endswith('xz') else open
    with op(name,'rt') as f:
        return json.load(f)

def nested(T):
    """Rebuild the nested tree from the flat lists."""
    rot, cmp_, rows, sizes = iter(T['rotations']), iter(T['comparisons']), iter(T['rows']), iter(T['sizes'])
    kinds, at = iter(T['kinds']), 0
    G, W = T['gaps'], T['weights']
    def go(m):
        nonlocal at
        k = next(kinds)
        if k == 'r':
            t = next(rot)
            return ['r',t]+[go(m) for _ in range(m)]
        if k == 'o':
            c = next(cmp_)
            return ['o',c]+[go(m) for _ in range(2)]
        s = next(sizes); keys = []; x = 0
        for g in G[at:at+s]:
            x += g; keys.append(x)
        w = W[at:at+s]; at += s
        return ['l',next(rows),[list(p) for p in zip(keys,w)]]
    return go

SPECIAL = {0:(0,-1),1:(0,-2),2:(0,1)}
def prim(v):
    if type(v) is int:
        return SPECIAL[v]
    x, y = v[0], v[1]
    g = gcd(x,y)
    return (x//g,y//g)

class Conv:
    def __init__(self, proof):
        self.C = C = V.Cover(proof)
        # Integer polygon: N_i = f_i n_i, D <N_i,x> <= g_i.
        self.N = []; h = []
        for (x,y),o in zip(C.normals,C.offsets):
            f = lcm(x.denominator,y.denominator)
            f = Q(f,gcd(int(x*f),int(y*f)))
            self.N.append((int(x*f),int(y*f))); h.append(o*f)
        self.fac = [Q(a[0])/n[0] if n[0] else Q(a[1])/n[1] for a,n in zip(self.N,C.normals)]
        self.D = lcm(*(x.denominator for x in h))
        self.g = [int(x*self.D) for x in h]
        self.T, self.kap, self.B = [], [], []
        for b in C.branches:
            w = [q/self.fac[i] for i,q in b]      # weights for N_i
            k = Q(lcm(*(q.denominator for q in w)))
            z = [int(q*k) for q in w]
            k /= gcd(*z); z = [int(q*k) for q in w]
            self.T.append([(i,a) for (i,_),a in zip(b,z)])
            self.kap.append(k)
            self.B.append((sum(a*self.g[i] for (i,_),a in zip(b,z)),[(a*self.N[i][0],a*self.N[i][1]) for (i,_),a in zip(b,z)]))
        self.picks = C.picks
        self.stat = [0,0,0]
        self.bits = []

    def rot(self, t):
        w = Q(t); a, b = w.numerator, w.denominator
        c, s, d = b*b-a*a, 2*a*b, a*a+b*b
        g = gcd(c,s,d)
        return c//g, s//g, d//g

    def walk(self, node, path, prior):
        """The tree with nodes (kind, data, children, number of cases)."""
        if node[0] == 'r':
            r = self.rot(node[1])
            rows = self.C.rows(node[1])
            self.stat[0] += 1
            kids = [self.walk(node[2+k],path+[(row,r,k)],prior) for k,row in enumerate(rows)]
            return ('R',r,kids,sum(k[3] for k in kids))
        if node[0] == 'o':
            c = node[1]
            if len(node) == 6: c, rest = node[1:4], node[4:]
            else: rest = node[2:]
            es, i, j = c
            ids = V.labels([p[0] for p in path],es,prior)
            self.stat[1] += 1
            kids = [self.walk(rest[0],path,prior+[(ids[i],ids[j])]),
                    self.walk(rest[1],path,prior+[(ids[j],ids[i])])]
            return ('C',(prim(ids[i]),prim(ids[j])),kids,sum(k[3] for k in kids))
        self.stat[2] += 1
        return ('L',self.leaf(node[1],node[2],path,prior),[],1)

    def leaf(self, es, kw, path, prior):
        ids = V.labels([p[0] for p in path],es,prior)
        n = len(ids)
        r = sum(v[0] > 0 for v in ids[3:])
        new = lambda c: c if c < 2 else r+2 if c == 2 else c-1 if c < 3+r else c
        A = [None]*n
        for c,v in enumerate(ids): A[new(c)] = prim(v)
        assert len(set(A)) == n
        index = {v:c for c,v in enumerate(ids)}
        at = lambda v: new(v if type(v) is int else index[v])
        # real weights of the integer rows
        sup, flo, st, wk = [], Q(0), [], []
        names = [('s',e,None) for e in es]+[('w',e,q) for e in es for q in range(path[e][2])]
        rows = [path[e][0][1] for e in es]
        for e in es: rows += path[e][0][2]
        L = len(path)
        for k,w in kw:
            if k < n*n:
                i, j = divmod(k,n)
                v = ids[i]
                f = Q(2 if v == 1 else 1) if type(v) is int else Q(v[2],gcd(v[0],v[1]))
                sup.append((new(i),new(j),Q(w)/f))
            elif k == n*n:
                flo = Q(w)
            else:
                kind, e, q = names[k-n*n-1]
                hr, row = rows[k-n*n-1]
                (_, (c,s,d), kk) = path[e]
                b = kk if kind == 's' else q
                z = [at(t[0]) for t in row]
                # row = +- sum w_i M n_i ; the integer row is d*kap times that
                W = Q(w)/(d*self.kap[b])
                (st if kind == 's' else wk).append((L-1-e,W,z) if kind == 's' else (L-1-e,q,W,z))
        allw = [x[2] for x in sup]+[flo]+[x[1] for x in st]+[x[2] for x in wk]
        big = max(allw); low = min(x for x in allw if x > 0)
        pri = [(prim(a),prim(b)) for a,b in prior]
        P2 = [(pt[1],pt[2]) for pt in reversed(path)]
        for bits,digits in [(b,d) for b in (4,6,8,12,16,24,40) for d in (3,4,6,10,60)]:
            S = Q(2)**bits/low
            R = lambda x: int(x*S+Q(1,2))
            def few(x):
                """Round to a few digits."""
                x = R(x); k = max(len(str(x))-digits,0)
                return (x+5*10**k//10)//10**k*10**k
            lf = dict(R=A[2:2+r],L=A[r+3:],sup=[(i,j,few(w)) for i,j,w in sup if R(w)],flo=few(flo),
                      st=[(e,R(w),z) for e,w,z in st if R(w)],wk=[(e,q,R(w),z) for e,q,w,z in wk if R(w)])
            res = self.check(lf,A,r,P2,pri)
            if res: break
        else:
            raise ValueError('leaf fails')
        self.bits.append((bits,digits))
        lf['pr'], lf['fs'] = res
        # the checker keeps the earlier branches of a rotation in reverse order
        lf['wk'] = [(e,P2[e][1]-1-q,w,z) for e,q,w,z in lf['wk']]
        return lf

    def check(self, lf, A, r, path, pri):
        n = len(A)
        X = [[0,0] for _ in A]
        def add(i,x,y):
            X[i][0] += x; X[i][1] += y
        for i,j,w in lf['sup']:
            x, y = A[i]
            add(i,w*x,w*y); add(j,-w*x,-w*y)
        add(1,lf['flo'],0); add(0,-lf['flo'],0)
        rhs = 0
        for e,b,w,z in [(e,path[e][1],w,z) for e,w,z in lf['st']]+[(e,q,-w,z) for e,q,w,z in lf['wk']]:
            c, s, d = path[e][0]
            G, vs = self.B[b]
            rhs += w*d*G
            assert len(vs) == len(z)
            for (x,y),k in zip(vs,z):
                add(k,w*(c*x-s*y),w*(s*x+c*y))
        if rhs <= 0 or self.total(lf,A,path) >= 2**112: return None
        M = (rhs*rhs-1)//(self.D**2)
        S = [(0,0)]
        for x,y in X: S.append((S[-1][0]+x,S[-1][1]+y))
        assert S[-1] == (0,0)
        used, fs = [], []
        idx = {v:i for i,v in enumerate(A)}
        cand = [(idx[a],idx[b]) for a,b in pri if a in idx and b in idx]
        inn = lambda i,j,x: i <= x < j
        for i in range(1,n+1):
            co = i <= r+2
            js = range(1,n+1) if i == 1 else range(2,r+3) if co else range(r+3,n+1)
            ex = lambda ab: (inn(i,j,ab[0]) and not inn(i,j,ab[1])) if co else (inn(i,j,ab[1]) and not inn(i,j,ab[0]))
            f = []
            for j in js:
                p, q = S[i], S[j]
                if (p[0]-q[0])**2+(p[1]-q[1])**2 <= M: continue
                f.append(j)
                if j <= i or any(ex(ab) for ab in used): continue
                for ab in cand:
                    if ex(ab):
                        used.append(ab); break
                else: return None
            fs.append(f)
        return used, fs

    def total(self, lf, A, path):
        """A bound for all partial sums."""
        s = lambda v: abs(v[0])+abs(v[1])
        t = 2*lf['flo']+sum(2*w*s(A[i]) for i,_,w in lf['sup'])
        for b,e,w in [(path[e][1],e,w) for e,w,_ in lf['st']]+[(q,e,w) for e,q,w,_ in lf['wk']]:
            c, d, _ = path[e][0]
            t += w*sum(abs(c*x-d*y)+abs(d*x+c*y) for x,y in self.B[b][1])
        self.most = max(getattr(self,'most',0),t)
        return t

def short(x):
    s = str(x); t = s.rstrip('0')
    return s if len(s)-len(t) < 3 else '%se%d'%(t,len(s)-len(t))

class Writer:
    """Text with a table of vectors in front."""
    def __init__(self):
        self.tab, self.out = {}, []
    def v(self, u):
        return self.tab.setdefault(u,len(self.tab))
    def tree(self, t, parts=None):
        kind, data, kids, size = t
        if parts is not None and id(t) in parts:
            self.out.append('P'); return
        if kind == 'R':
            self.out.append('R %d %d %d'%data)
        elif kind == 'C':
            self.out.append('C %d %d'%(self.v(data[0]),self.v(data[1])))
        else:
            lf = data
            w = ['L',len(lf['R']),len(lf['L'])]+[self.v(u) for u in lf['R']+lf['L']]
            n = max([q[0] for q in lf['sup']],default=-1)+1
            w += [n]
            for i in range(n):
                g = [q for q in lf['sup'] if q[0] == i]
                w += [len(g)]+[short(x) for q in g for x in q[1:]]
            w += [short(lf['flo']),len(lf['st'])]
            for e,a,z in lf['st']: w += [e,short(a),len(z)]+z
            w += [len(lf['wk'])]
            for e,q,a,z in lf['wk']: w += [e,q,short(a),len(z)]+z
            w += [len(lf['pr'])]+[x for q in lf['pr'] for x in q]+[len(lf['fs'])]
            for f in lf['fs']: w += [len(f)]+f
            self.out.append(' '.join(map(str,w)))
        for k in kids:
            self.tree(k,parts)
    def text(self, head=''):
        return head+' '.join([str(len(self.tab))]+['%d %d'%u for u in self.tab])+'\n'+'\n'.join(self.out)

def split(t, n):
    return [t] if t[3] <= n else [p for k in t[2] for p in split(k,n)]

if __name__ == '__main__':
    proof = load(sys.argv[1])
    out = sys.argv[2]
    files = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    K = Conv(proof)
    root = proof['root'] if 'root' in proof else nested(proof['tree'])(len(proof['branches']))
    t = K.walk(root,[],[])
    if len(sys.argv) > 5:
        import pickle; pickle.dump(t,open(sys.argv[5],'wb'))
    parts = split(t,n)
    os.makedirs(out,exist_ok=True)
    W = Writer(); W.tree(t,{id(p) for p in parts})
    open(out+'/top.txt','w').write(W.text())
    total, done, at = t[3], 0, 0
    for k in range(files):
        W = Writer(); a = at
        while at < len(parts) and (k == files-1 or done < total*(k+1)/files):
            W.tree(parts[at]); done += parts[at][3]; at += 1
        open(out+'/%d.txt'%k,'w').write(W.text('%d %d '%(a,at-a)))
    assert at == len(parts) and done == total
    from collections import Counter
    print('rotations, comparisons, cases:',K.stat,'parts:',len(parts))
    print('bits and digits:',Counter(K.bits).most_common(12),'largest total: 2 ^',__import__('math').log2(K.most))
