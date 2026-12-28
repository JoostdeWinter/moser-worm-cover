"""Write the Lean files of a polygon: data/name/inner*.txt, the folder MoserPolygon/Name, Solution.lean and
Challenge.lean. Usage, from the folder tools: python3 shape.py shape.txt Name
The folder ../data/name must hold the files that the C++ program wrote (setting LEAN)."""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import math, sys
Name = sys.argv[2]; low = Name.lower()
WORD = {6:'six',7:'seven',8:'eight',9:'nine',10:'ten',11:'eleven',12:'twelve',13:'thirteen',14:'fourteen',15:'fifteen',16:'sixteen',17:'seventeen',18:'eighteen'}
t = list(map(int,open(sys.argv[1]).read().split())); m = t[0]
sides = [t[1+3*i:4+3*i] for i in range(m)]          # X Y H: (X/10000) x + (Y/10000) y <= H/1000000
normals = [(Q(x,10000),Q(y,10000)) for x,y,h in sides]; offsets = [Q(h,10**6) for x,y,h in sides]
N = [(x//gcd(x,y),y//gcd(x,y)) for x,y,h in sides]
lim = [o*Q(10000,gcd(x,y)) for (x,y,h),o in zip(sides,offsets)]
data = Path('../data')/low
pol = [list(map(int,l.split())) for l in open(data/'polygons')]
D = pol[0][0]; assert all((q*D).denominator == 1 for q in lim); g = [int(q*D) for q in lim]
cr = lambda u,v: u[0]*v[1]-u[1]*v[0]
# balanced sets, in the order of the proof program
tri, KB, ws = [], [], []
for i in range(m):
    for j in range(i+1,m):
        for k in range(j+1,m):
            w = [cr(N[j],N[k]),cr(N[k],N[i]),cr(N[i],N[j])]
            if all(x < 0 for x in w): w = [-x for x in w]
            if not all(x > 0 for x in w): continue
            q = gcd(*w); w = [x//q for x in w]
            tri.append((i,j,k)); ws.append(w)
            KB.append((sum(a*g[s] for a,s in zip(w,(i,j,k))),[(a*N[s][0],a*N[s][1]) for a,s in zip(w,(i,j,k))]))
parts = len([1 for f in data.glob('*.txt') if f.stem.isdigit()])
def balanced(N, g):
    out = []; m = len(N)
    for i in range(m):
        for j in range(i+1,m):
            for k in range(j+1,m):
                w = [cr(N[j],N[k]),cr(N[k],N[i]),cr(N[i],N[j])]
                if all(x < 0 for x in w): w = [-x for x in w]
                if not all(x > 0 for x in w): continue
                q = gcd(*w); w = [x//q for x in w]
                out.append(((i,j,k),w,sum(a*g[s] for a,s in zip(w,(i,j,k))),[(a*N[s][0],a*N[s][1]) for a,s in zip(w,(i,j,k))]))
    return out
def directions(N):
    """For every run of sides whose normals lie in an open half-plane, a direction that is opposite to all of them."""
    m = len(N); an = [math.atan2(y,x) for x,y in N]; out = []
    runs = []
    for s in range(m):
        r = [s]
        for k in range(1,m):
            i = (s+k)%m
            if cr(N[s],N[i]) <= 0 or (an[i]-an[s])%(2*math.pi) >= math.pi: break
            r.append(i)
        runs.append(r)
    for r in runs:
        if any(set(r) < set(q) for q in runs): continue
        a = an[r[0]]; b = a+((an[r[-1]]-a)%(2*math.pi))/2
        for scale in (10,100,1000,10**5,10**7):
            d = (-round(scale*math.cos(b)),-round(scale*math.sin(b)))
            if all(N[i][0]*d[0]+N[i][1]*d[1] < 0 for i in r): break
        else: raise ValueError('direction')
        out.append(d)
    return out
# the polygons inside, for the command load_polygons
lines = []
for q in pol[1:]:
    k = q[0]; S = [q[1+5*i:6+5*i] for i in range(k)]
    n = [(x//gcd(x,y),y//gcd(x,y)) for _,_,x,y,_ in S]; h = []
    for _,_,x,y,o in S:
        z = Q(o*D,100*gcd(x,y)); assert z.denominator == 1; h.append(int(z))
    T = balanced(n,h)
    if q is pol[-1]:
        assert n == N and h == g; break
    cert = []
    for i in range(m):
        if N[i] in n:
            u = n.index(N[i]); assert h[u] <= g[i]; cert.append((u,u,0,1,0,1)); continue
        for u in range(k):
            v = (u+1)%k; r = cr(n[u],n[v]); a = cr(N[i],n[v]); b = cr(n[u],N[i])
            if r > 0 and a >= 0 and b >= 0 and a*h[u]+b*h[v] <= r*g[i]:
                z = gcd(r,a,b); cert.append((u,v,0,a//z,b//z,r//z)); break
        else: raise ValueError('a polygon is not inside')
    ds = directions(n)
    f = lambda l: ' '.join(str(y) for x in l for y in x)
    lines.append(' '.join([str(k),f(n),' '.join(map(str,h)),str(len(T)),f([(*t[0],*t[1]) for t in T]),str(len(ds)),f(ds),str(m),f(cert),
        ' '.join(str(t[2])+' '+f(t[3]) for t in T)]))
CH, PF = 40, 5    # polygons in a list, lists in a file
chunks = [lines[i:i+CH] for i in range(0,len(lines),CH)]
polys = [list(range(i,min(i+PF,len(chunks)))) for i in range(0,len(chunks),PF)]
for f,ks in enumerate(polys):
    with open(data/('inner%d.txt'%f),'w') as F: F.write('\n'.join([str(len(ks))]+[y for k in ks for y in ['%d %d'%(k,len(chunks[k]))]+chunks[k]]))
print('polygons inside:',len(lines))
sides_ = WORD[m]
out = Path('..')/'MoserPolygon'/Name; out.mkdir(exist_ok=True)
ang = [math.atan2(y,x)%(2*math.pi) for x,y in N]
order = sorted(range(m),key=lambda i: ang[i])
k = order.index(0); assert order[k:]+order[:k] == list(range(m)), 'sides in order'
# corners: side i-1 meets side i;  D <N_i,x> = g_i
P = []
for i in range(m):
    a, b = N[i-1], N[i]; d = cr(a,b)
    P.append((Q(g[i-1]*b[1]-g[i]*a[1],d*D),Q(a[0]*g[i]-b[0]*g[i-1],d*D)))
e = lcm(*(t.denominator for p in P for t in p))
area = sum(cr(P[i-1],P[i]) for i in range(m))/2
v = lambda x,y: '⟨%d, %d, %d, %d⟩'%(max(x,0),max(-x,0),max(y,0),max(-y,0))
far = max(((i,j) for i in range(m) for j in range(m)),key=lambda t: (P[t[0]][0]-P[t[1]][0])**2+(P[t[0]][1]-P[t[1]][1])**2)
Ts = ['⟨%d, %d, %d, %d, %d, %d⟩'%(*a,*w) for a,w in zip(tri,ws)]
# directions: every other triple lies on one side of a line
dirs = directions(N)
V4 = lambda l: '['+', '.join(l)+']'
B = V4('⟨%d, %s⟩'%(b,', '.join(v(*x) for x in vs)) for b,vs in KB)
a = '%d'%area.numerator, '%d'%area.denominator
(out/'Base.lean').write_text(f'''module

public import MoserPolygon.Shape

/-!
# The {sides_}-sided shape

A convex polygon with {sides_} sides and area `{str(float(area))[:17]}…`.
-/

@[expose] public section

namespace MoserWorm.Polygon

def {low} : Shape where
  N := {V4(v(*x) for x in N)}
  h := {g}
  D := {D}
  P := [{(","+chr(10)+"    ").join(v(int(x*e),int(y*e)) for x,y in P)}]
  e := {e}
  T := {V4(Ts)}
  dirs := {V4(v(*d) for d in dirs)}
  far := {far}

theorem {low}_ok : {low}.OK := by decide +kernel

end MoserWorm.Polygon

end
''')
for f,ks in enumerate(polys):
    (out/('Inner%02d.lean'%f)).write_text(f'''module

public import MoserPolygon.{Name}.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons {Name} "data/{low}/inner{f}.txt"

namespace {Name}

'''+'\n'.join(f'''theorem ok_{k} : ∀ I ∈ inner_{k}, I.OK {low} := by decide +kernel
theorem eq_{k} : inner_{k}.map (Shape.Inner.sets {low}) = FL_{k} := by decide +kernel
theorem small_{k} : ∀ s ∈ FL_{k}, ∀ b ∈ s, b.Small := by decide +kernel''' for k in ks)+f'''

end {Name}

end MoserWorm.Polygon

end
''')
K_ = range(len(chunks))
allk = lambda name: 'by\n'+'\n'.join(f'  refine List.forall_mem_cons.mpr ⟨{name}_{k}, ?_⟩' for k in K_)+'\n  exact List.forall_mem_nil _'
(out/'Shape.lean').write_text(f'''module

public import MoserPolygon.{Name}.Base
{chr(10).join('public import MoserPolygon.%s.Inner%02d'%(Name,f) for f in range(len(polys)))}

/-! All polygons inside the given one -/

@[expose] public section

namespace MoserWorm.Polygon.{Name}

def D : ℕ := {D}
noncomputable def K : Set MoserWorm.Plane := {low}.K
theorem D_pos : 0 < D := by decide
/-- the balanced sets of the polygon itself -/
def F0 : List Br := {B}
theorem F0_eq : {low}.B = F0 := by decide +kernel
theorem F0_small : ∀ b ∈ F0, b.Small := by decide +kernel

noncomputable def inner : List (List Shape.Inner) := [{', '.join('inner_%d'%k for k in K_)}]
noncomputable def FL : List (List (List Br)) := [{', '.join('FL_%d'%k for k in K_)}]
/-- The balanced sets of polygon `f`. -/
noncomputable def F (f : ℕ) : List Br := Shape.pickSets FL F0 f

theorem FL_small : ∀ l ∈ FL, ∀ s ∈ l, ∀ b ∈ s, b.Small := {allk('small')}
theorem F_small (f : ℕ) : ∀ b ∈ F f, b.Small := Shape.pick_small FL_small F0_small f
theorem FL_eq : (inner.map fun l => l.map (Shape.Inner.sets {low})) = FL := by
  simp only [inner, FL, List.map_cons, List.map_nil, {', '.join('eq_%d'%k for k in K_)}]
/-- They all lie inside the given polygon. -/
theorem inner_ok : ∀ l ∈ inner, ∀ I ∈ l, I.OK {low} := {allk('ok')}
theorem F_eq : {low}.family inner = F := by
  funext f; rw [Shape.family, FL_eq, F0_eq, F]

end MoserWorm.Polygon.{Name}

end
''')
wd = len(str(parts-1))
name = lambda k: 'Part%0*d'%(max(wd,2),k)
for k in range(parts):
    (out/(name(k)+'.lean')).write_text(f'''module

public import MoserPolygon.{Name}.Shape
import MoserPolygon.Load

public section

namespace MoserWorm.Polygon
check_cases {Name} "data/{low}/{k}.txt"
end MoserWorm.Polygon

end
''')
# the shape in plain inequalities, with the numbers of the proof file
def term(q, z, first):
    n, d = abs(q.numerator), q.denominator
    s = ('-' if q < 0 else '') if first else (' - ' if q < 0 else ' + ')
    if d == 1: return s+(f'{z}' if n == 1 else f'{n} * {z}')
    return s+(f'({n} / {d})' if first and q < 0 else f'{n} / {d}')+f' * {z}'
rows = []
for (x,y),o in zip(normals,offsets):
    x, y, o = Q(x), Q(y), Q(o)
    rows.append(term(x,'z.re',True)+term(y,'z.im',False)+f' ≤ {o.numerator} / {o.denominator}')
box = lambda ind: (' ∧\n'+' '*ind).join(rows)
hs = ', '.join(f'h{i}' for i in range(m))
key1 = '\n'.join(f'    have h{i} := (key {i} _ _ _ _ {g[i]} rfl rfl z).mp (H {i} (by decide))' for i in range(m))
key2 = '\n'.join(f'    · refine (key {i} _ _ _ _ {g[i]} rfl rfl z).mpr ?_; push_cast; linarith' for i in range(m))
imports = '\n'.join(f'public import MoserPolygon.{Name}.{name(k)}' for k in range(parts))
frac = f'''({a[0]} /
      {a[1]})'''
(out/'Cover.lean').write_text(f'''module

{imports}
public import MoserPolygon.{Name}.Shape
import MoserPolygon.Load
import Mathlib.Tactic

/-! # The {sides_}-sided shape covers every curve of length one -/

@[expose] public section

open MeasureTheory MoserWorm

namespace MoserWorm.Polygon

assemble_cases {Name}

/-- Every curve of length one fits in the shape after a rotation and a translation. -/
theorem {low}_covers : IsConvexRigidUniversalCover {low}.K :=
  Shape.covers {low}_ok {Name}.inner_ok fun W => {Name}.F_eq ▸ {Name}.holds W

/-- The area of the shape. -/
theorem {low}_area : volume {low}.K = ENNReal.ofReal
    {frac} := by
  have h := Shape.K_area {low}_ok {a[0]}
    {a[1]} (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem optimalRigidArea_le_{low} : optimalRigidArea ≤ ENNReal.ofReal
    {frac} :=
  {low}_area ▸ optimalRigidArea_le {low}_covers

/-- The shape in plain inequalities. -/
theorem {low}_K_eq : {low}.K = {{z : ℂ |
    {box(4)}}} := by
  have key (i : ℕ) (a b c d h : ℕ) (hn : {low}.n i = ⟨a, b, c, d⟩) (hc : {low}.c i = h) (z : ℂ) :
      (({low}.D : ℝ) * dot ({low}.n i) z ≤ {low}.c i ↔
        {D} * (((a : ℝ) - b) * z.re + ((c : ℝ) - d) * z.im) ≤ h) := by
    rw [hn, hc]; exact Iff.rfl
  ext z
  constructor
  · intro H
{key1}
    push_cast at {hs.replace(',','')}
    refine ⟨{', '.join('?_' for _ in range(m))}⟩ <;> linarith
  · rintro ⟨{hs}⟩ i hi
    have hi' : i < {m} := hi
    interval_cases i
{key2}

/-- **Main result for the {sides_}-sided shape**, stated without the definitions of this project except
for `IsConvexRigidUniversalCover`: convex, and every curve of length one fits after a rotation and a
translation. -/
theorem {low}_main : ∃ K : Set ℂ, K = {{z : ℂ |
      {box(6)}}} ∧
    IsConvexRigidUniversalCover K ∧ volume K = ENNReal.ofReal
      {frac} :=
  ⟨{low}.K, {low}_K_eq, {low}_covers, {low}_area⟩

end MoserWorm.Polygon

end
''')
state = f'''theorem moser_{low} : ∃ K : Set ℂ, K = {{z : ℂ |
      {box(6)}}} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      {frac} := '''
Path('../Solution.lean').write_text(f'''module

public import MoserWormCover.WormDefs
public import MoserPolygon.{Name}.Cover

@[expose] public section

{state}
  MoserWorm.Polygon.{low}_main

end
''')
old = Path('../Challenge.lean').read_text()
i, j = old.index('The theorem `moser_'), old.index('The definitions are those')
text = f'''The theorem `moser_{low}` gives a convex polygon with {sides_} sides that covers every such curve. Its
area is `{str(float(area))[:13]}…`, so the constant is at most this number. The theorem does not say that this is
the smallest possible area. If reflections are allowed, a smaller cover is known (Ethan Keller,
arXiv:2609.21968, area `0.24633…`).

'''
last = f'''/-- The set `K` given by these {sides_} inequalities is convex, every curve of length one fits in it after
a rotation and a translation, and its area is this fraction. -/
'''
Path('../Challenge.lean').write_text(old[:i]+text+old[j:old.index('/-- The set `K` given')]+last+state+'by sorry\n')
print('area',area,float(area),'dirs',len(dirs),'far',far,'e digits',len(str(e)),'B digits',max(len(str(b)) for b,_ in KB))
