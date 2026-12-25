"""Turns the output of polysearch.py into the small file that verify.py reads.
Usage: python3 shrink.py found.json.gz cover.json.xz [number of processes]

Rows with weight zero are removed together with the contacts that only they used.
The weights then get as few digits as the exact test allows. Every row has total
zero, so any positive weights are allowed as long as the length test passes. A final
case that does not need the split above it replaces that split. Each changed case is
tested with the exact rules of verify.py."""
import gzip, json, lzma, multiprocessing, os, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import verify as V

sys.setrecursionlimit(100000)
SCALES, x = [], 3.0
while x < 1e13:
    if not SCALES or int(x) > SCALES[-1]:
        SCALES.append(int(x))
    x *= 1.12

def passes(path, es, items, prior):
    try:
        V.leaf(path,es,[k for k,_ in items],[w for _,w in items],prior,C.scale)
        return True
    except ValueError:
        return False

def renumber(path, es, items, prior, new_es, new_prior):
    """The same inequality with fewer selected rows or comparisons, or None."""
    a, b = V.labels(path,es,prior), V.labels(path,new_es,new_prior)
    n, m, pos = len(a), len(b), {v:i for i,v in enumerate(b)}
    start, at = {}, m*m+1+len(new_es)
    for i,e in enumerate(new_es):
        start[e] = (m*m+1+i,at)
        at += len(path[e][2])
    where, at = {}, n*n+1+len(es)
    for i,e in enumerate(es):
        where[n*n+1+i] = start[e][0] if e in start else None
        for q in range(len(path[e][2])):
            where[at] = start[e][1]+q if e in start else None
            at += 1
    out = []
    for k,w in items:
        if k < n*n:
            i, j = a[k//n], a[k%n]
            if i not in pos or j not in pos:
                return None
            k = pos[i]*m+pos[j]
        else:
            k = m*m if k == n*n else where[k]
        out.append((k,w))
    return sorted(out)

def slim(path, node, prior):
    _, es, items = node
    items = sorted(map(tuple,items))
    nn = len(V.labels(path,es,prior))**2
    owner, at = {}, nn+1+len(es)
    for i,e in enumerate(es):
        owner[nn+1+i] = e
        for _ in path[e][2]:
            owner[at] = e
            at += 1
    used = {owner[k] for k,_ in items if k > nn}
    if len(used) < len(es):
        short = [e for e in es if e in used]
        new = renumber(path,es,items,prior,short,prior)
        if new and passes(path,short,new,prior):
            es, items = short, new
    top, best = max(w for _,w in items), items
    def attempt(g):
        new = [(k,(w*SCALES[g]+top//2)//top) for k,w in items]
        new = [z for z in new if z[1]]
        return new if passes(path,es,new,prior) else None
    lo, hi = 0, len(SCALES)
    while lo < hi:
        mid = (lo+hi)//2
        new = attempt(mid)
        if new:
            best, hi = new, mid
        else:
            lo = mid+1
    for g in range(max(0,lo-4),lo):
        new = attempt(g)
        if new:
            best = new
            break
    return ['l',es,best]

def go(node, path, prior):
    if node[0] == 'l':
        return slim(path,node,prior)
    out = []
    if node[0] == 'r':
        for row,child in zip(C.rows(node[1]),node[2:]):
            c = go(child,path+[row],prior)
            if c[0] == 'l' and len(path) not in c[1] and passes(path,c[1],c[2],prior):
                return c
            out.append(c)
        return ['r',node[1]]+out
    _, es, i, j, a, b = node
    ids = V.labels(path,es,prior)
    for child,pair in ((a,(ids[i],ids[j])),(b,(ids[j],ids[i]))):
        c = go(child,path,prior+[pair])
        if c[0] == 'l':
            new = renumber(path,c[1],c[2],prior+[pair],c[1],prior)
            if new and passes(path,c[1],new,prior):
                return ['l',c[1],new]
        out.append(c)
    return ['o',es,i,j]+out

def init(head):
    global C
    C = V.Cover(head)

def job(args):
    turns, node, prior = args
    return go(node,[C.rows(t)[k] for t,k in turns],prior)

def width(node):
    return 2 if node[0] == 'o' else len(C.branches)

def size(node):
    return 1 if node[0] == 'l' else sum(map(size,node[-width(node):]))

def split(node, turns, path, prior, jobs):
    if node[0] == 'l' or size(node) <= 400:
        jobs.append((turns,node,prior))
        return ['job',len(jobs)-1]
    if node[0] == 'r':
        return node[:2]+[split(c,turns+[(node[1],k)],path+[row],prior,jobs)
                         for k,(row,c) in enumerate(zip(C.rows(node[1]),node[2:]))]
    _, es, i, j, a, b = node
    ids = V.labels(path,es,prior)
    return node[:4]+[split(a,turns,path,prior+[(ids[i],ids[j])],jobs),split(b,turns,path,prior+[(ids[j],ids[i])],jobs)]

def streams(root, done):
    """Store the tree in preorder, with equal kinds of data next to each other."""
    T = dict(kinds=[],rotations=[],comparisons=[],rows=[],sizes=[],gaps=[],weights=[])
    todo = [root]
    while todo:
        n = todo.pop()
        if n[0] == 'job':
            n = done[n[1]]
        T['kinds'].append(n[0])
        if n[0] == 'r':
            T['rotations'].append(n[1])
            todo += n[:1:-1]
        elif n[0] == 'o':
            T['comparisons'].append(n[1:4])
            todo += [n[5],n[4]]
        else:
            T['rows'].append(n[1])
            T['sizes'].append(len(n[2]))
            last = 0
            for k,w in n[2]:
                T['gaps'].append(k-last)
                T['weights'].append(w)
                last = k
    T['kinds'] = ''.join(T['kinds'])
    return T

if __name__ == '__main__':
    with gzip.open(sys.argv[1],'rt') as f:
        proof = json.load(f)
    root = proof.pop('root')
    init(proof)
    jobs = []
    plan = split(root,[],[],[],jobs)
    with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count(),init,(proof,)) as pool:
        done = pool.map(job,jobs,chunksize=1)
    proof['tree'] = streams(plan,done)
    with lzma.open(sys.argv[2],'wt',preset=9 | lzma.PRESET_EXTREME) as f:
        json.dump(proof,f,separators=(',',':'))
    print('final cases',size(root),'->',len(proof['tree']['sizes']))
