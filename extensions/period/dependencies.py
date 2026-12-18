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
    'FastLaw.Hom.total_bound':['FastLaw.Hom.homogeneous','FastLaw.canonical_bits','FastLaw.Hom.execute_eq','FastLaw.Hom.every_table','FastLaw.Hom.every_pair','FastLaw.Hom.every_input','FastLaw.Hom.queue_bound','FastLaw.Hom.bit_bound','FastLaw.Hom.table_work','FastLaw.Setup.setup_spec','FastLaw.Setup.rounds','FastLaw.Binary.multiply_correct','FastLaw.Division.gcdBits_spec','FastLaw.Division.divBits_spec','FastLaw.Bareiss.safe_table','FastLaw.gram_det_sym_iff','FastLaw.Bareiss.condensation','FastLaw.Bareiss.table_verdict','FastLaw.Hom.lower_degree','FastLaw.pair_bidegree','WG.Public.matrix'],
    'FastLaw.Hom.homogeneous':['FastLaw.Hom.selected','FastLaw.Hom.all_pairs','FastLaw.Hom.clear_independent','FastLaw.Hom.push_iff','FastLaw.Bareiss.table_verdict','FastLaw.rationalFinal'],
    'FastLaw.Bareiss.safe_table':['FastLaw.Bareiss.reword_table','FastLaw.Bareiss.reword_step','FastLaw.reword_gram_minor_height'],
    'FastLaw.Hom.directions_independent':[],
    'FastLaw.pair_scale_iff':[],
    'FastLaw.Bareiss.exact_division':['FastLaw.Bareiss.condensation'],
    'FastLaw.theoremC':['FastLaw.rationalFinal','FastLaw.quad_stabilize','FastLaw.period_B','FastLaw.testGrowth','WG.Public.matrix','FastLaw.pair_spec','FastLaw.verdict_iff'],
    'FastLaw.period_exact':['FastLaw.primeOrbit_bound','FastLaw.binary_degree','FastLaw.necessary','FastLaw.realize_monic','FastLaw.commute_hit'],
    'FastLaw.shortest':['FastLaw.L_tight','FastLaw.B_tight','LawBound.charZero_length','LawBound.quartic_dimension','FastLaw.rationalFinal'],
    'FastLaw.budgets':['FastLaw.price_upper','FastLaw.N_tight','FastLaw.counts','FastLaw.testGrowth'],
    'FastLaw.N_lower':['FastLaw.B_lower'],
    'FastLaw.least_order_degree':['FastLaw.nested_orbits','FastLaw.minimal_split'],
    'FastLaw.reduced_degree':['FastLaw.cyclotomic_shift','FastLaw.scaling_support','FastLaw.period_dvd_orbit'],
    'FastLaw.gram_minor_height':['FastLaw.gram_entry_height','FastLaw.minor_height','FastLaw.gram_width','WG.Height.word'],
    'FastLaw.bareiss_numerator_height':[],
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
    if name in ('FastLaw.theoremC','FastLaw.shortest','FastLaw.budgets','FastLaw.Hom.total_bound','FastLaw.Hom.homogeneous'):
        assert not {'FastLaw.reduced_degree','FastLaw.least_order_degree','FastLaw.exhaustive','WG.Short.certificate'}.intersection(reach)
    assert set(skip).isdisjoint(reach),(name,sorted(set(skip).intersection(reach)))
    results[name]=dict(declarations=len(reach),required={t:reach[t] for t in targets})
print(json.dumps(dict(roots=results,absent=skip,edge_count=sum(map(len,graph.values()))),indent=2))
