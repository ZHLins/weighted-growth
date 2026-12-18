"""Reproducible differential checks. These are not theorem proofs."""
from pathlib import Path
import sys, random, json
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p))
import rank_growth as rg
from split_exact import split_squarefree
from sympy import Matrix, Poly, Symbol, QQ, eye
from itertools import product, combinations
rng=random.Random(178826)
def colperm(d):
    order=list(range(d))
    rng.shuffle(order)
    return tuple(tuple(rng.choice((-1,1)) if j==order[i] else 0 for j in range(d)) for i in range(d))
def run():
    checked={}
    binary=[(x[:2],x[2:]) for x in product(range(2),repeat=4)]
    count=0
    for i,x in enumerate(binary):
        for y in binary[i:]:
            a=[x,y]
            b=rg.rank_growth(a)
            units=[Matrix(g) for g in a if Matrix(g).det()!=0]
            short=units+[g*h for g in units for h in units]
            squares=[g*g for g in short]
            assert b.slow==all(u*v==v*u for u,v in combinations(squares,2)),a
            count+=1
    checked['binary_2x2_unordered_with_replacement']=count
    print('binary checked',file=sys.stderr)
    for i in range(40):
        x,y=colperm(3),colperm(3)
        z=tuple(tuple(0 if j==2 else v for j,v in enumerate(row)) for row in colperm(3))
        assert rg.rank_growth([x,y,z]).slow
        assert rg.rank_growth([x,y,z],project=False).slow
    checked['signed_partial_permutation_3x3']=40
    print('partial checked',file=sys.stderr)
    for _ in range(35):
        def padded():
            while True:
                u=[rng.choice((-1,0,1)) for _ in range(4)]
                if u[0]*u[3]!=u[1]*u[2]:
                    return ((u[0],u[1],0),(u[2],u[3],0),(0,0,0))
        x,y=padded(),padded()
        small=[tuple(row[:2] for row in z[:2]) for z in (x,y)]
        expected=rg.virtually_nilpotent(small)
        if expected:
            # Use a finite alphabet in the positive branch to keep this a short test.
            small=[colperm(2),colperm(2)]
            x,y=[tuple(row+(0,) for row in g)+((0,0,0),) for g in small]
            assert rg.virtually_nilpotent(small)
        assert rg.rank_growth([x,y]).slow == expected
        assert rg.rank_growth([x,y],project=False).slow == expected
    checked['padded_GL2_vs_group_test']=35
    print('padded checked',file=sys.stderr)
    u=Symbol('u')
    for _ in range(90):
        f=Poly(1,u,domain=QQ)
        for j in range(rng.randint(1,4)):
            f*=Poly.from_list([rng.randint(1,4)]+[rng.randint(-13,13) for i in range(rng.randint(1,4))],u,domain=QQ)
        f=f.sqf_part().monic()
        computed=split_squarefree(f)
        reference=[x.monic() for x,k in f.factor_list()[1]]
        assert sorted(map(str,computed))==sorted(map(str,reference)),f
    checked["squarefree_factor_comparisons"]=90
    print(json.dumps(checked,indent=2))
if __name__=='__main__':run()
