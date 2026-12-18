"""Independent checks of multiplicity budgets and previously counted orders."""
from order_checks import search
from fractions import Fraction
from math import gcd, isqrt
import json

def phi(t):
    res=t
    for p in range(2,isqrt(t)+1):
        if t%p==0:
            res-=res//p
            while t%p==0:t//=p
    return res if t==1 else res-res//t

def check(d):
    tab=search(d)
    by_order={}
    for rec in tab["splits"]:
        t=rec["order"]
        # Verify every ordered split through the divisor pairs, independently of the sieve.
        best=0
        for m in range(1,isqrt(t)+1):
            if t%m or gcd(m,t//m)>1:continue
            x,y=phi(m),phi(t//m)
            best=max(best,(d-y)//x,(d-x)//y)
        assert best==rec["weight"] and phi(t)==rec["totient"]
        by_order[t]=best
    if d<=10:
        # Work in Q/Z. No coprimality assumption on the two input orders.
        r=[(Fraction(i,j),phi(j)) for j in range(1,2*(d-1)**2+1) if phi(j)<d
           for i in range(j) if gcd(i,j)==1]
        heights={}
        for a,x in r:
            for b,y in r:
                if x+y<=d:
                    z=(a+b)%1
                    heights[z]=max(heights.get(z,0),(d-y)//x)
        assert {z.denominator for z in heights}==set(by_order)
        assert all(v==by_order[z.denominator] for z,v in heights.items())
        assert sum(heights.values())==tab['weighted_sum']
    R=sum(phi(t) for t in by_order)
    W=tab["weighted_sum"]
    assert 4*W<=d*d*len(by_order)
    assert W>=R+2*(d-2)+6*max(d-3,0)
    if d>=4:
        assert W>=R+sum(row['totient'] for row in search(d//2)['splits'])
    return dict(d=d,orders=len(by_order),R=R,W=W,previous=2*R+4*(d-1)+4*(d-2),bound=tab['length_bound'])

if __name__=='__main__':
    print(json.dumps([check(d) for d in [2,3,4,5,6,10,20,50,100]],indent=2))
