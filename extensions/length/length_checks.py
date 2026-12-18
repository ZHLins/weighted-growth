"""Exact diagnostics. Run with Python 3.10 or later. No third-party packages."""
from itertools import product, combinations_with_replacement
from fractions import Fraction
from math import comb, gcd
import json

def count(d):
    # Each factor a satisfies phi(a) <= d - 1 and a <= 2 phi(a)^2.
    end = 2 * (d-1)**2
    phi = list(range(end+1))
    for p in range(2, end+1):
        if phi[p] == p:
            for j in range(p, end+1, p):
                phi[j] -= phi[j] // p
    factors = [a for a in range(1,end+1) if phi[a] < d]
    orders = {}
    for a,b in combinations_with_replacement(factors,2):
        if gcd(a,b)==1 and phi[a]+phi[b]<=d:
            weight = phi[a]*phi[b]
            assert orders.setdefault(a*b, weight)==weight
    total = sum(orders.values())
    if d<=10:
        roots = [(Fraction(j,m),phi[m]) for m in factors for j in range(m) if gcd(j,m)==1]
        ratios = {(x-y)%1 for x,i in roots for y,j in roots if i+j<=d}
        assert len(ratios)==total and {r.denominator for r in ratios}==set(orders)
    return dict(d=d, distinct_orders=len(orders), R=total, distinct_roots_bound=2*total,
                including_ends=2*total+4*(d-1), full_bound=2*total+4*(d-1)+4*(d-2))

def runs(w):
    a=[0]
    for b in w:
        if b=='x':
            a[-1]+=1
        else:
            a.append(0)
    return a

def action(w,b,c):
    # Evaluate from the right. The last homogeneous coordinate stays one.
    s=[0]*b
    for ch in reversed(w):
        if ch=='x':
            s[0]+=1
        else:
            s=[c*z+y for z,y in zip(s,[0]+s[:-1])]
    return s

def jordan_test():
    comparisons=0
    for n in range(10):
        for w in product('xy',repeat=n):
            a=runs(w)
            assert a==runs(reversed(w))[::-1]
            for b in range(1,6):
                for c in (-1,0,1):
                    t=[sum(comb(i,j)*a[i]*c**(i-j) for i in range(j,len(a))) for j in range(b)]
                    assert t==action(w,b,c)
                    comparisons+=1
    # The two-dimensional optimal law must pass in both orientations.
    for u,v in [('xyxxyyyx','xyyyxxyx'), ('yxyyxxxy','yxxxyyxy')]:
        for c in (-1,0,1):
            assert action(u,1,c)==action(v,1,c)
            assert action(u[::-1],1,c)==action(v[::-1],1,c)
    return comparisons

if __name__=='__main__':
    rows=[count(d) for d in (2,3,4,5,6,10,20,50,100)]
    assert [x['full_bound'] for x in rows[:6]]==[8,28,44,76,148,772]
    print(json.dumps(dict(jordan_comparisons=jordan_test(), table=rows),indent=2))
