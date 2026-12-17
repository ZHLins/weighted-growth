"""Compare the native and WebAssembly records. No Lean code is run here."""
from pathlib import Path
import collections, re, json, sys
here=Path(__file__).resolve().parent
ver=here.parent
root=ver.parent
sys.path.insert(0,str(ver))
from ledger import MAIN,ADDED,HIST,verify,read,need,sha
def rows(raw):
    c=re.findall(r'^([DTUP])\|(.+)$',raw,re.M)
    need(len(c)==len({n for k,n in c})>0,'duplicate declaration')
    need('control: accepted True.intro, rejected Nat.zero at target True, trust 0' in raw.splitlines(),'control')
    count=sum(k in 'DT' for k,n in c)
    need(f'kernel replay OK: {count} verified' in raw.splitlines(),'conclusion')
    return sorted(c)
def refs(raw):
    return {tuple(l[2:].split('\t')) for l in raw.splitlines() if l.startswith('E|')}
for name,roots in [('WeightedGrowth',MAIN),('joint',MAIN+ADDED),('History',HIST)]:
    files=['WeightedGrowth','Further'] if name=='joint' else [name]
    src='\n'.join(read(root/'lean'/(n+'.lean')) for n in files)
    old=ver/name
    for n in files:
        need(sha(root/'lean'/(n+'.lean')) in read(old/'source.sha256'),n)
    raw=read(here/(name+'-kernel.txt'))
    ax=read(here/(name+'-axioms.txt'))
    tbl,trees,db,reports=verify(src,ax,raw,roots)
    need(tbl==read(old/'dependencies.tsv')==read(here/(name+'-dependencies.tsv')),'root counts')
    need(ax.strip()==read(old/'axioms.txt').strip(),'axioms and signatures')
    need(rows(raw)==rows(read(old/'kernel.txt')),'names and kinds')
    need(refs(raw)==refs(read(old/'kernel.txt')),'edges')
    need(all(db[a] in 'DT' and db[b] in 'DT' for a,b in refs(raw)),'excluded dependencies')
    if name!='WeightedGrowth':
        need(rows(raw)==rows(read(ver/'secondary/results'/(name+'.txt'))),'secondary checker')
    print(name,'matches,',sum(k=='T' for k in db.values()),'theorems')
need(read(here/'ScanExamples.txt').splitlines()==read(root/'checks/ScanExamples.txt').splitlines(),'examples')
print('Native and WASM records agree. Both native Lean4Lean checks match the standard declaration ledgers.')

need(read(here/'objects.sha256')==read(ver/'secondary/results/objects.sha256'),'object provenance')
need(read(root/'checks/MainResults.txt').strip()==read(here/'MainResults.txt').strip(),'statement output')
for ln in read(here/'inputs.sha256').splitlines():
    h,n=ln.split('  ',1)
    need(sha(root/n)==h,'native input '+n)
print('The selected statement output, source digests and object lists match.')
