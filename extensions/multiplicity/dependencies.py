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
ns='LawBound.'
root=ns+'charZero_length'
paths=tree(root)
required=['WG.Public.matrix','Constants.Common']+[ns+x for x in [
    'common_rat','tower_length','weighted_test','distinct_binary','tower_value','tower_law',
    'budget_iff','initial_equal','tower_dvd','length_by_order','common_reverse']]
assert all(a in paths for a in required)
assert all(not a.startswith(ns) for a in tree('WG.Public.matrix'))
assert all(a not in paths for a in [ns+'tower10',ns+'orderCertificate10',ns+'prime_products',ns+'near_quartic'])
qr=tree(ns+'quartic_dimension')
more=[ns+x for x in ['charZero_length','distinct_quartic','collision','pair_moment','heavy_pairs','dyadic_sum']]
assert all(a in qr for a in more)
assert not any('Certificate' in a and a.startswith(ns) for a in qr)
samples={}
for d in [2,3,4,5,6,10]:
    p=tree(ns+'tower'+str(d))
    assert ns+'weighted_test' in p and ns+'orderCertificate'+str(d) in p
    samples[d]=len(p)
print(json.dumps(dict(root=root,reachable_including_root=len(paths),
      paths={a:paths[a] for a in required},example_sizes=samples,
      dimension_dependencies=len(qr),dimension_paths={a:qr[a] for a in more},
      excluded_reachable=[a for a in qr if index[a] not in 'DT']),indent=2))
