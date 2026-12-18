"""Check the project edges in the native log against both declaration ledgers."""
import json,sys
from pathlib import Path
from collections import defaultdict,deque
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'records'
def lines(n):return (base/(n+'.txt')).read_text(encoding='utf8').splitlines()
def ledger(s):return {l[2:]:l[0] for l in s if l.startswith(('T|','D|','U|','P|'))}
native=lines('CheckNative')
index=ledger(native)
assert index==ledger(lines('CheckSecond'))
graph=defaultdict(set)
for line in native:
    if line.startswith('E|'):
        a,b=line[2:].split('\t')
        assert index[a] in 'DT' and index[b] in 'DT'
        graph[a].add(b)
def tree(root):
    assert index[root]=='T'
    paths={root:[root]}
    todo=deque([root])
    while todo:
        a=todo.popleft()
        for b in sorted(graph[a]):
            if b not in paths:
                paths[b]=paths[a]+[b]
                todo.append(b)
    return paths
checks={
    'InfiniteGrowth.characterization':['InfiniteGrowth.every_space','WG.Public.matrix','InfiniteGrowth.finite_alternative','InfiniteGrowth.binary_growth','InfiniteGrowth.binary_split'],
    'InfiniteGrowth.every_space':['InfiniteGrowth.binary_local','InfiniteGrowth.binary_fourth_ne','InfiniteGrowth.extend_ball'],
    'ShortLaw.shortest':['ShortLaw.common','ShortLaw.length_upper','ShortLaw.Qupper_sharp',
        'LawBound.charZero_length','LawBound.quartic_dimension','ShortLaw.rationalLaw'],
    'ShortLaw.theoremC':['ShortLaw.rationalLaw','ShortLaw.testGrowth','WG.Public.matrix'],
    'ShortLaw.unbounded':['ShortLaw.path_bound','ShortLaw.Path.read'],
    'ShortLaw.local_matrix':['WG.Public.matrix'],
    'ShortLaw.local_rational':['ShortLaw.common','ShortLaw.local_matrix'],
    'InfiniteGrowth.binary_counterexample':['InfiniteGrowth.many','InfiniteGrowth.binary_local','InfiniteGrowth.binary_fifth','InfiniteGrowth.binary_growth'],
    'InfiniteGrowth.counterexample':['InfiniteGrowth.many','InfiniteGrowth.locally_zero','InfiniteGrowth.local_growth'],
    'FCGrowth.large_of_generated':['FCGrowth.collect','FCGrowth.finite_part','WG.Rate.expensive','WG.Rate.compare'],
    'Lamp.boundary':['Lamp.local_finite','Lamp.fast','Lamp.products_lower'],
    'Lamp.products_all':['Lamp.prefix_table','Lamp.partial_cross'],
    'Lamp.exponent_four':['Lamp.order_four'],
    'Lamp.generated_not_fc':[],
    'WG.Public.matrix':[],
    'WG.Uniform.theoremC':[],
    'WG.Rate.rateEquality':[]
}
skip=['WG.Short.certificate','WG.Short.lower','WG.Eight.optimal']+['LawBound.tower'+str(d) for d in [2,3,4,5,6,10]]
results={}
for name,targets in checks.items():
    reach=tree(name)
    assert all(t in reach for t in targets),(name,[t for t in targets if t not in reach])
    assert set(skip).isdisjoint(reach),(name,sorted(set(skip).intersection(reach)))
    results[name]=dict(declarations=len(reach),required={t:reach[t] for t in targets})
print(json.dumps(dict(roots=results,absent=skip,edge_count=sum(map(len,graph.values()))),indent=2))
