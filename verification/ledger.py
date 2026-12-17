"""Check the recorded replay, axiom reports and project references. Python 3.10+."""
from pathlib import Path
import re, hashlib, collections, csv, sys
MAIN = ['WG.Large.theoremA','WG.Public.matrix','WG.Journal.conjecture44','WG.Uniform.theoremC','WG.EndToEnd.full_time','WG.Valid.allStrings',
'WG.Large.conjecture45','WG.Large.conjecture46','WG.Journal.three_claims','WG.Journal.independent_generators','WG.Journal.free_embedding',
'WG.Journal.real_ball_iff','WG.Journal.weak_roots_semigroup','WG.Forward.spectral','WG.Forward.positiveAlternative','WG.Forward.finiteCase',
'WG.Forward.theoremB','WG.Public.theoremB','WG.Passage.localToGlobal','WG.Passage.finiteOfPositive','WG.Forward.linear']
MAIN += ['WG.Rate.rateEquality', 'WG.Eight.optimal', 'WG.Short.lower', 'WG.Eight.shortest', 'WG.Eight.eight', 'WG.TwoStep.criterion', 'WG.TwoStep.oneFails', 'WG.Short.certificate', 'WG.Squares.commuteSquares', 'WG.Rate.expensive', 'WG.Rate.recover', 'WG.Rate.joint', 'WG.Rate.compare', 'WG.Rate.reduceLabels']
ADDED = ['WG.Sparse.rich', 'WG.Sparse.weak_input', 'WG.Sparse.example23', 'WG.LocalTree.locally_two', 'WG.LocalTree.read_bits', 'WG.LocalTree.exponential', 'WG.LocalTree.log_rate', 'WG.LocalTree.example24', 'WG.Width.cauchyBinet', 'WG.Width.width', 'WG.Width.path', 'WG.Width.components', 'WG.Width.lemma51', 'WG.Width.representation', 'WG.Width.matrix', 'WG.FGWord.constants', 'WG.FGWord.transfer', 'WG.FGWord.frobeniusSpan', 'WG.FGWord.groupSwaps', 'WG.FGWord.result', 'WG.FGWord.zeroCase', 'WG.FGWord.primeCase', 'WG.FGWord.proposition61', 'WG.Many.coordinate', 'WG.Many.vary', 'WG.Many.familyTest', 'WG.Many.representatives', 'WG.RankDeletion.factor', 'WG.RankDeletion.corner', 'WG.RankDeletion.sets', 'WG.RankDeletion.erase_free', 'WG.RankDeletion.none_left', 'WG.RankDeletion.deleteLow', 'WG.RankDeletion.no_letters', 'WG.RankDeletion.alternative', 'WG.RankDeletion.erase_growth', 'WG.RankDeletion.deleteGrowth', 'WG.Scan.cost', 'WG.Scan.gives', 'WG.Scan.propose_good', 'WG.Scan.threeScans', 'WG.LocalTree.rateWitness', 'WG.LocalTree.cost_formula']
HIST = ['WG.Page687.theorem52','WG.Generated.theorem52_generated']
def need(x,what):
    if not x: raise ValueError(what)
def read(p): return p.read_text(encoding='utf-8')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def walk(edges,x):
    parent={x:None}
    q=collections.deque([x])
    while q:
        a=q.popleft()
        for b in sorted(edges.get(a,())):
            if b not in parent:
                parent[b]=a
                q.append(b)
    return parent
def route(tree,x):
    p=[]
    while x is not None:
        p.append(x)
        x=tree[x]
    return ' -> '.join(reversed(p))
def verify(src,axioms,raw,roots):
    rows=raw.splitlines()
    need('control: accepted True.intro, rejected Nat.zero at target True, trust 0' in rows,'calibration')
    pairs=re.findall(r'^([DTUP])\|(.+)$',raw,re.M)
    ledger={n:k for k,n in pairs}
    need(len(ledger)==len(pairs)>0,'duplicate names')
    skipped={n for n,k in ledger.items() if k in 'UP'}
    num=sum(k=='T' for k in ledger.values())
    need(f'module: {len(pairs)} constants, {num} theorems, {len(skipped)} skipped' in rows,'counts')
    need(rows[-1]==f'kernel replay OK: {len(pairs)-len(skipped)} verified','end marker')
    reports=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)\s*$",axioms,re.M)
    targets=re.findall(r'^#print axioms (\S+)',src,re.M)
    need(sorted(targets)==sorted(n for n,_ in reports) and len(set(targets))==len(targets)>0,'axiom coverage')
    for n,deps in reports:
        need(ledger[n] in 'TD' and {d.strip() for d in deps.split(',') if d.strip()} <= {'propext','Classical.choice','Quot.sound'},n)
    edges=collections.defaultdict(set)
    for line in rows:
        if not line.startswith('E|'): continue
        a,b=line[2:].split('\t')
        need(ledger[a] in 'DT' and b in ledger,line)
        edges[a].add(b)
    need(sum(map(len,edges.values()))>0,'no references')
    out=['root\treachable_including_root\ttheorems\tskipped']
    paths={}
    for x in roots:
        need(ledger[x]=='T' and x in targets,x)
        p=walk(edges,x)
        paths[x]=p
        overlap=skipped.intersection(p)
        need(not overlap,str(overlap))
        out.append(f"{x}\t{len(p)}\t{sum(ledger[a]=='T' for a in p)}\t{len(overlap)}")
    if 'WG.Public.matrix' in paths:
        need({'WG.Forward.spectral','WG.Passage.localToGlobal','WG.Forward.linear'}<=set(paths['WG.Public.matrix']),'incomplete proof path')
        need('WG.Public.matrix' in paths['WG.Journal.conjecture44'],'missing bridge')
        checks={
             'WG.Rate.rateEquality':{'WG.Rate.joint','WG.Rate.expensive','WG.Rate.compare','WG.Rate.reduceLabels','WG.Gr.separate'},
             'WG.Eight.optimal':{'WG.Public.matrix','WG.Short.lower','WG.Short.certificate','WG.Eight.eight','WG.Squares.commuteSquares'},
             'WG.TwoStep.criterion':{'WG.Public.matrix','WG.Squares.commuteSquares'}}
        for k,needed in checks.items():
            need(needed<=set(paths[k]),str(needed-set(paths[k])))
    print(len(ledger),'constants,',len(reports),'axiom reports,',sum(not d for n,d in reports),'without axioms,',sum(map(len,edges.values())),'distinct references')
    return '\n'.join(out)+'\n',paths,ledger,reports
if __name__=='__main__':
    base=Path(__file__).resolve().parents[1]
    for name,roots in [('WeightedGrowth',MAIN),('History',HIST)]:
        d=base/'verification'/name
        src=base/'lean'/(name+'.lean')
        need(sha(src)==read(d/'source.sha256').split()[0],name)
        out,paths,ledger,reports=verify(read(src),read(d/'axioms.txt'),read(d/'kernel.txt'),roots)
        need(out==read(d/'dependencies.tsv'),'summary mismatch')
        with (d/'replayed.tsv').open(encoding='utf8',newline='') as f:
            need(list(csv.reader(f,delimiter='\t'))==[['kind','name']]+[list(p) for p in sorted((k,n) for n,k in ledger.items())],'ledger mismatch')
        print(out,end='')

    j=base/'verification/joint'
    for line in read(j/'source.sha256').splitlines():
        h,n=line.split('  ',1)
        f=(j if n=='KernelCheck.lean' else base/'lean')/n
        need(sha(f)==h,n)
    for n in ['WeightedGrowth.lean','Further.lean']:
        need(sha(base/'lean'/n) in read(j/'run.txt'),n)
    need(sha(j/'replay.txt') in read(j/'run.txt'),'replay body')
    need(read(j/'KernelCheck.lean').endswith(read(j/'replay.txt')),'kernel input')
    a=read(base/'verification/WeightedGrowth/axioms.txt')+'\n'+read(j/'extension.txt')
    need(a.strip()==read(j/'axioms.txt').strip(),'combined source output')
    src=read(base/'lean/WeightedGrowth.lean')+'\n'+read(base/'lean/Further.lean')
    out,trees,db,_=verify(src,a,read(j/'kernel.txt'),MAIN+ADDED)
    need(out==read(j/'dependencies.tsv'),'joint reference counts')
    with (j/'replayed.tsv').open(encoding='utf8',newline='') as f:
        need(list(csv.reader(f,delimiter='\t'))==[['kind','name']]+[list(p) for p in sorted((k,n) for n,k in db.items())],'joint ledger')
    skips=sorted((k,n) for n,k in db.items() if k in 'UP')
    need(sorted(tuple(row.split('\t')) for row in read(j/'skipped.tsv').splitlines()[1:])==skips,'skipped entries')
    for row in read(j/'paths.txt').splitlines():
        if not row.strip():continue
        parts=row.split(' -> ')
        need(route(trees[parts[0]],parts[-1])==row,'route mismatch')
    print(out,end='')
    print('Verified the recorded evidence for the base, historical and joint checks.')
