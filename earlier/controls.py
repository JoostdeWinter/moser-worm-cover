"""Recheck the effect of order constraints, then test deliberately corrupted inputs."""
from copy import deepcopy
from verify import read, verify, leaf, labels, rows, pentagon, check, cross

def run():
    data = read()
    normals,_ = pentagon()
    total = missed = weak = needed = 0
    sample = None
    def visit(node,path,order):
        nonlocal total,missed,sample,weak,needed
        if node[0]=='r':
            for child,row in zip(node[2:],rows(node[1],normals)):
                visit(child,path+[row],order)
        elif node[0]=='o':
            _,es,i,j,u,v=node
            ids=labels(path,es,order)
            visit(u,path,order+[(ids[i],ids[j])])
            visit(v,path,order+[(ids[j],ids[i])])
        else:
            ids=labels(path,node[1],order)
            for x,y in zip(ids[3:],ids[4:]):
                check(x[0]*y[0]<0 or cross(x,y)>0,'duplicate positive ray')
            last=len(ids)**2+len(node[1])
            stripped=[w for w in node[2] if w[0]<=last]
            if len(stripped)<len(node[2]):
                weak+=1
                try:
                    leaf(path,[node[0],node[1],stripped],order)
                except ValueError as exc:
                    check(str(exc)=='insufficient bound','unrelated failure')
                    needed+=1
            if not order:
                return
            total+=1
            leaf(path,node,order)
            try:
                leaf(path,node,order,relax=True)
            except ValueError as exc:
                check(str(exc)=='insufficient bound','unrelated failure')
                missed+=1
                if sample is None:
                    sample=path,node,order
    visit(data['root'],[],[])
    print(needed,'of',weak,'leaves using the cut-side inequalities fail after their removal.')
    print(missed,'of',total,'leaves with comparisons fail when those comparisons are ignored.')
    check(missed>0,'missing order control')
    path,node,order=sample
    def reject(why,fn):
        try:
            fn()
        except (ValueError,TypeError) as exc:
            print('Rejected',why,'/',str(exc))
            return
        raise RuntimeError('accepted '+why)
    copy=deepcopy(node)
    copy[2][0][1]=-1
    reject('negative multiplier',lambda:leaf(path,copy,order))
    copy=deepcopy(node)
    copy[2][0][0]=0
    reject('diagonal support row',lambda:leaf(path,copy,order))
    copy=deepcopy(node)
    copy[1][0]=len(path)
    reject('unassigned escape',lambda:leaf(path,copy,order))
    copy=deepcopy(node)
    copy[2]=[]
    reject('empty proof',lambda:leaf(path,copy,order))
    root=data['root']
    reject('missing rotation alternative',lambda:verify(dict(data,root=root[:-1])))
    reject('reflection node',lambda:verify(dict(data,root=['reflect']+root[1:])))
    reject('changed offsets',lambda:verify(dict(data,d=data['d']+1)))
    reject('self comparison',lambda:verify(dict(data,root=['r',root[1],['o',[0],1,1,None,None],None,None])))
    print('PASS. Eight deliberately corrupted inputs rejected.')

def lower_controls():
    import kite
    data = kite.load()
    def reject(obj):
        try:
            kite.replay(obj)
        except ArithmeticError as exc:
            print("Rejected lower-bound change /",str(exc))
            return
        raise RuntimeError("accepted corrupt lower certificate")
    reject(dict(data,tree=data["tree"][:1]))
    reject(dict(data,tree=[-2]))
    reject(dict(data,arcs=[[-1,".52",".8"]]+data["arcs"][1:]))
    cycles=deepcopy(data["cycles"])
    cycles[0][1].reverse()
    reject(dict(data,cycles=cycles))
    print("PASS. Four corrupted lower-bound inputs rejected.")

if __name__=='__main__':
    run()
    lower_controls()
