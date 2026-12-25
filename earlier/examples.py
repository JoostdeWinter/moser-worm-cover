"""Check the illustrative placements of the segment and all 23 test arcs."""
from fractions import Fraction as Q
from verify import A, B, C, D0, DEN, check
from kite import arc, load
TURNS = ['1',
         '1',
         '1',
         '-4562729/846102',
         '5716698/7050001',
         '1',
         '1',
         '1',
         '1',
         '1',
         '2039489/2609143',
         '1',
         '6952879/9528504',
         '1',
         '-12804561/8966404',
         '1',
         '1',
         '1',
         '1',
         '1',
         '6429261/8073713',
         '1']

def examples():
    c,d=Q(C,DEN), Q(D0,DEN)
    # The segment fits across the long diagonal.
    check(A/2<min(c-B/2,d),'straight segment')
    # The two endpoints are (r,+/-1/4). The apex is (r-sqrt(3)/4,0).
    # All three vertices fit, and each squared link length is 3/16+1/16.
    r=Q(11,25)
    check(A/4<r<min(c-B/4,d) and 16*r*r>3, 'two-link arc')
    curves=load()['arcs']
    check(len(curves)==len(TURNS)==22,'arc count')
    result=[]
    for spec,turn in zip(curves,TURNS):
        H,points=arc(spec)
        t=Q(turn)
        co,si=(1-t*t)/(1+t*t),2*t/(1+t*t)
        check(co*co+si*si==1,'rotation')
        rotated=[((co*x-si*y)/H,(si*x+co*y)/H) for x,y in points]
        left=max(-x-A*y for x,y in rotated)
        right=max(-x+A*y for x,y in rotated)
        dx,dy=(left+right)/2,(left-right)/(2*A)
        placed=[(x+dx,y+dy) for x,y in rotated]
        slack=min(c-max(x+B*abs(y) for x,y in placed),d-max(x for x,y in placed))
        placed=[(x+slack/2,y) for x,y in placed]
        check(all(A*abs(y)<x<min(c-B*abs(y),d) for x,y in placed),'placement')
        result.append(placed)
    return result

if __name__=='__main__':
    examples()
    print('PASS. Straight segment, two-link arc and 22 three-link placements.')
