"""Numerical search for a proof that a convex polygon covers every curve of length 1.
It solves linear programs and splits cases until every case is closed. Its output
counts only after shrink.py, verify.py and audit.py have accepted it. See README.md."""
from fractions import Fraction as Q
import json,math,sys,time,os,traceback,queue,gzip
from pathlib import Path
import numpy as np
from scipy.optimize._highspy._core import _Highs
from scipy.spatial import ConvexHull
from functools import lru_cache
import multiprocessing as mp

CFG=json.load(open(os.environ['CFG']))
baseN=[(Q(x),Q(y)) for x,y in CFG['normals']]
offs=[Q(h) for h in CFG['offsets']]
def cr(u,v):return u[0]*v[1]-u[1]*v[0]
def circuits(N):
    out=[];m=len(N)
    for i in range(m):
        for j in range(i+1,m):
            if cr(N[i],N[j])==0 and N[i][0]*N[j][0]+N[i][1]*N[j][1]<0:
                k=0 if N[j][0] else 1
                out.append(((i,j),(-N[j][k]/N[i][k] if N[i][k] else Q(1),Q(1))))
    for i in range(m):
        for j in range(i+1,m):
            for k in range(j+1,m):
                a,b,c=cr(N[j],N[k]),cr(N[k],N[i]),cr(N[i],N[j])
                if a<0 and b<0 and c<0:a,b,c=-a,-b,-c
                if a>0 and b>0 and c>0:out.append(((i,j,k),(a/c,b/c,Q(1))))
    return out
def fixsum(N,T,W):return all(sum(w*N[i][d] for i,w in zip(T,W))==0 for d in(0,1))
ALL=circuits(baseN);assert all(fixsum(baseN,T,W) for T,W in ALL)
ORD=CFG.get('order') or [list(T) for T,W in ALL]
assert sorted(map(tuple,ORD))==sorted(T for T,W in ALL),ALL
WT={T:W for T,W in ALL}
groups=[[(i,w) for i,w in zip(T,WT[tuple(T)])] for T in ORD]
HQ=[sum(w*offs[i] for i,w in g) for g in groups]
hs=np.array([float(h) for h in HQ]);NB=len(groups)
def unit(p):
    p=Q(p)
    return (1-p*p)/(1+p*p),2*p/(1+p*p)

@lru_cache(maxsize=8192)
def branches(par):
    c,s=unit(par)
    U=[(c*x-s*y,c*y+s*x) for x,y in baseN]
    return [[(U[i],float(t)*float(U[i][0]),float(t)*float(U[i][1])) for i,t in group] for group in groups]
def pick(k,q):
    # which contact of branch k stands in for each normal of branch q
    r=[]
    T=[i for i,_ in groups[k]]
    for i,_ in groups[q]:
        if i in T:r.append(T.index(i));continue
        def cs(j):
            u,v=baseN[i],baseN[j];return float(u[0]*v[0]+u[1]*v[1])/math.sqrt(float((u[0]**2+u[1]**2)*(v[0]**2+v[1]**2)))
        r.append(max(range(len(T)),key=lambda z:cs(T[z])))
    return r
PICK=[[pick(k,q) for q in range(k)] for k in range(NB)]
def key(v):
    return (v[0]<0,v[1]/v[0])
def labels(path,es,order):
    used={v for e in es for v,_,_ in path[e][2] if v[0]}
    used.update(v for pair in order for v in pair if not isinstance(v,int))
    return [(0,-1),(0,-1),(0,1)]+sorted(used,key=key)
def ct(v):
    return v if v[0] else (0,1 if v[1]>0 else -1)
@lru_cache(maxsize=500)
def prefixes(kR,kL,box):
    (a,b,c,d)=box
    L,R=3+kR,3
    sub=[]
    def add(l,r,z=-1):
        m=np.zeros(3+kR+kL)
        m[l:r]=1
        if z>=0:m[z]=1
        sub.append(m)
    for i in range(c,kL):
        for j in range(i+1,kL+1):add(L+i,L+j)
    for i in range(d+1):add(L+i,L+kL,0)
    for i in range(a,kR+1):add(R,R+i,1)
    for i in range(b):
        for j in range(i+1,b+1):add(R+i,R+j)
    return np.array(sub)
def visited(C,kR):
    flip=(C[:,1:2]>0)|(C[:,3:3+kR].sum(axis=1,keepdims=True)>0)
    return np.where(flip,1-C,C)
def solve(es,path,order,tol=3e-9,target=1.000000006,niter=32):
    lab=labels(path,es,order)
    kr=sum(v[0]>0 for v in lab)
    n=len(lab);kl=n-3-kr
    idx={v:i for i,v in enumerate(lab)}
    def ix(j):return j if isinstance(j,int) else idx[j]
    C=prefixes(kr,kl,(0,kr,0,kl))
    if order:
        V=visited(C,kr)
        filt=np.ones(len(V),dtype=bool)
        for before,after in order:filt&=(V[:,ix(before)]>=V[:,ix(after)])
        C=C[filt]
    xm,ym=np.array(lab,dtype=float).T
    ring=[0,1]+list(range(3,3+kr))+[2]+list(range(3+kr,n))
    idx1=np.array(ring+ring)
    idx2=np.array(ring[1:]+ring[:1]+ring[-1:]+ring[:-1])
    rows=[path[e][2] for e in es]
    B=[hs[path[e][1]] for e in es]
    for e in es:
        par,side,terms=path[e]
        for q in range(side):
            other=branches(par)[q];cm=PICK[side][q]
            rows.append([(terms[z][0],-t[1],-t[2]) for z,t in zip(cm,other)])
            B.append(-hs[q])
    ind=np.r_[idx1*n+idx2,np.arange(n*n,n*n+1+len(rows))]
    arrays=[]
    for d,m in enumerate([xm,ym]):
        W=np.empty((len(C),len(ind)))
        W[:,:2*n]=((C[:,idx1]-C[:,idx2])*m[None,idx1])
        W[:,2*n]=(C[:,1]-C[:,0])*(1-d)
        for j,row in enumerate(rows):
            W[:,2*n+1+j]=sum(t[d+1]*C[:,idx[ct(t[0])]] for t in row)
        arrays.append(W)
    X,Y=arrays
    geo=(lab,kr,kl,None,C)
    obj=np.zeros(len(ind));obj[-len(B):]=-np.array(B)
    return optimize(X,Y,obj,geo,ind,n,len(rows),tol,target,niter)
def optimize(X,Y,obj,geo,ind,num,rowscount,tol,target,niter):
    A=_Highs()
    A.setOptionValue("output_flag",False)
    A.setOptionValue("threads",1)
    A.setOptionValue("presolve","off")
    A.setOptionValue("primal_feasibility_tolerance",max(1e-10,tol*.3))
    A.setOptionValue("dual_feasibility_tolerance",max(1e-10,tol*.3))
    A.setOptionValue("simplex_strategy",1)
    n=X.shape[1]

    A.addCols(n,obj,np.zeros(n),np.full(n,500.),0,np.zeros(n+1,dtype=np.int32),[],[])
    dualrows=[]
    def add(M):
        m=len(M)
        rows,cols=M.nonzero()
        data=M[rows,cols]
        ip=np.empty(len(M)+1,np.int32)
        ip[0]=0;np.cumsum(np.bincount(rows,minlength=len(M)),out=ip[1:])
        A.addRows(m,np.full(m,-np.inf),np.ones(m),len(data),ip,cols.astype(np.int32),data)
    l=len(X)
    r=np.arange(l)
    ux=np.repeat([1.,-1.,0.,0.],l)
    uy=np.repeat([0.,0.,1.,-1.],l)
    rr=np.tile(r,4)
    best=0
    bv=None
    for it in range(niter):
        add(ux[:,None]*X[rr]+uy[:,None]*Y[rr])
        dualrows.append((rr,ux,uy))
        A.run()
        w=np.maximum(0,np.array(A.getSolution().col_value))
        xx=X@w
        yy=Y@w
        lens=np.hypot(xx,yy)
        v=np.max(lens)
        result=-w@obj
        score=result/v if v>0 else 0
        if score>best:
            best=score;bv=w/v
        if best>target or v<1+tol or result<target and result-best<tol or v<=0:break
        rr=np.flatnonzero(lens>1+tol*.3)
        ux=xx[rr]/lens[rr]
        uy=yy[rr]/lens[rr]
    if bv is not None:
        q=np.zeros(num**2+1+rowscount)
        q[ind]=bv
        bv=q
    rr,ux,uy=map(np.concatenate,zip(*dualrows))
    z=-np.array(A.getSolution().row_dual)
    p=geo[4].T@np.array([np.bincount(rr,z*ux,minlength=l),np.bincount(rr,z*uy,minlength=l)]).T
    V=visited(geo[4],geo[1])
    zsum=np.bincount(rr,z,minlength=l)
    F=V.T@(zsum[:,None]*(1-V))
    return best,bv,result,it,p,geo,F

GV=[np.array([[[float(baseN[j][0]*w),float(baseN[j][1]*w)],[-float(baseN[j][1]*w),float(baseN[j][0]*w)]] for j,w in g]) for g in groups]
def best_rotations(points):
    z=points[np.unique(points.round(10),axis=0,return_index=True)[1]]
    if len(z)>8:
        try:z=z[ConvexHull(z).vertices]
        except Exception:pass
    M=[]
    for g,h in zip(GV,hs):
        acc=np.zeros((1,2))
        for t in g:acc=(acc[:,None,:]+(z@t.T)[None,:,:]).reshape(-1,2)
        M.append(acc/h)
    M=np.concatenate(M)
    if np.max(np.abs(M))<1e-10:return [(1.,'0')]
    try:H=ConvexHull(M)
    except Exception:return []
    dirs=H.equations;options=[]
    for i in np.argsort(-dirs[:,2])[:8]:
        if -dirs[i,2]>1-1.e-8: break
        t=np.arctan2(dirs[i,1],dirs[i,0])
        options.append((1+dirs[i,2],str(Q(math.tan(t/2)).limit_denominator(150000))))
    return options

def conflict(p,F):
    d=np.linalg.norm(p[None,:,:]-p[:,None,:],axis=2)
    a=np.minimum(F,F.T)
    vals=np.tril(np.minimum(a,d*.5),-1)
    k=vals.ravel().argmax()
    return float(vals.ravel()[k]),divmod(int(k),len(p))
def take(par,side):
    return (par,side,branches(par)[side])
def work(job):
    start=time.time()
    prefix,es,history,order=job
    path=[take(*z) for z in history]
    n=0;bad=0;warn=[]
    def loop(seq,path,es,order,pre=None):
        nonlocal n,bad
        n+=1
        val,w,upper,it,p,geo,F=pre if pre is not None else solve(es,path,order)
        def pending():
            trace=[(r,k)for r,k,t in path]
            return ['run',(seq,es,trace,order)]
        def fail(reason):
            nonlocal bad
            bad+=1
            r=['f',seq,reason,float(val),float(upper),np.unique(p.round(9),axis=0).tolist(),len(order),len(es)]
            warn.append(r)
            return r
        def close():
            terms=[(int(i),int(round(v*10**13)))for i,v in enumerate(w)if v>5.1e-14]
            return ['l',es,terms]
        if val>1.000000006:return close()
        if len(seq)>=130 or len(es)>=26 or len(order)>40:return fail('deep')
        if len(seq)-len(prefix)>=5 or n>=100:return pending()
        for retry in range(2):
            savings=[]
            for e,(par,j,r) in enumerate(path):
                if e in es:continue
                gap=sum((p[:,0]*x+p[:,1]*y).max()for v,x,y in r)-hs[j]
                if gap< -2e-6:savings.append((gap,e))
            if savings and len(es)<8:
                ss=es+[min(savings)[1]]
                r=solve(ss,path,order)
                if r[0]>val+2e-7:
                    es=ss;val,w,upper,it,p,geo,F=r
                    if val>1.000000006:return close()
                    continue
            break
        if len(es)>=5 and conflict(p,F)[0]<1.e-8:
            m=len(geo[0]);active=w[m*m+1:m*m+1+len(es)].copy()
            k=m*m+1+len(es)
            for i,e in enumerate(es):
                sd=path[e][1]
                active[i]+=w[k:k+sd].sum();k+=sd
            slim=[e for e,u in zip(es,active)if u>1e-7 or e==es[-1]]
            if 1<=len(slim)<len(es):
                r=solve(slim,path,order)
                if r[0]>val-1e-7:
                    es=slim;val,w,upper,it,p,geo,F=r
                    if val>1.000000006:return close()
        rate,(u,v)=conflict(p,F)
        if rate>1e-6:
            def name(i):return i if i<3 else geo[0][i]
            i,j=name(u),name(v)
            return ['o',es,u,v,loop(seq+'0',path,es,order+[(i,j)]),loop(seq+'1',path,es,order+[(j,i)])]
        choices=best_rotations(p)
        pars={r[0]for r in path}
        new=next((par for gap,par in choices if par not in pars),None)
        if new is None:return fail('gap')
        return ['r',new,*[loop(seq+str(j),path+[take(new,j)],es+[len(path)],order)for j in range(NB)]]
    try:
        tree=loop(prefix,path,es,order)
        return prefix,n,round(time.time()-start,3),tree,bad,warn
    except Exception:
        print('EXC',prefix,n,traceback.format_exc(),flush=True)
        return prefix,n,0,['f',prefix],1,[]
def todo(t):
    if t[0]=='run':return [t[1]]
    if t[0]in ('l','f'):return []
    return sum((todo(c) for c in t[-(NB if t[0]=='r' else 2):]),[])
def fill(t):
    if t[0]=='run':return fill(parts[t[1][0]])
    if t[0]in ('l','f'):return t
    m=NB if t[0]=='r' else 2
    return t[:-m]+[fill(c)for c in t[-m:]]
def compact(t):
    if t[0]=='run':return ['run',(t[1][0],)]
    if t[0]in ('l','f'):return t
    m=NB if t[0]=='r' else 2
    return t[:-m]+[compact(c)for c in t[-m:]]
if __name__=='__main__':
    workers=int(sys.argv[1]);tag=sys.argv[2];BADMAX=int(os.getenv('BADMAX','5'))
    first=os.getenv("FIRST","-21/20")
    root=['r',first,*[['run',(str(k),[0],[(first,k)],[])] for k in range(NB)]]
    parts={}
    t1=time.time();tp=t1
    q=queue.Queue()
    count=bad=done=pending=0
    print('branches',ORD,hs,flush=True)
    with mp.get_context("fork" if os.name!="nt" else "spawn").Pool(workers) as pool,open(tag+'.bad','w') as fout:
        def submit(job):
            global pending
            pending+=1
            pool.apply_async(work,(job,),callback=q.put,error_callback=q.put)
        for job in todo(root):submit(job)
        while pending:
            ans=q.get()
            if isinstance(ans,Exception):raise ans
            seq,n,dur,t,misses,warns=ans
            pending-=1
            parts[seq]=compact(t)
            count+=n;done+=1
            bad+=misses
            for r in warns:print(json.dumps(r),file=fout,flush=True)
            for job in todo(t):submit(job)
            if bad>=BADMAX or count>int(os.getenv("BUDGET","80000")):
                print('limit',bad,count,flush=True);sys.exit(1)
            if time.time()-tp>float(os.getenv('EVERY','10')) or not pending:
                tp=time.time();print('step',done,seq,n,dur,round(time.time()-t1,2),'pending',pending,'nodes',count,'bad',bad,flush=True)
        z=fill(root)
        print('final',bad,flush=True)
        Path(tag+'.json').write_text(json.dumps({'normals':CFG['normals'],'offsets':CFG['offsets'],'branches':ORD,'picks':PICK,'root':z},separators=(',',':')))

        if not bad:
            raw=Path(tag+'.json').read_bytes()
            Path(tag+'.json.gz').write_bytes(gzip.compress(raw,mtime=0))
