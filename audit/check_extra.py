"""Run with lake env python -B check_extra.py REPO NATIVE OUTPUT [--source LEAN4LEAN_SOURCE].
NATIVE must be the result of the paper's native.py --keep-olean.
No project module is imported into either replay environment."""
import argparse,sys,re,os,subprocess,shutil,hashlib,json
from pathlib import Path
a=argparse.ArgumentParser()
for name in ['repo','native','output']:a.add_argument(name,type=Path)
a.add_argument('--source',type=Path)
arg=a.parse_args()
here=Path(__file__).resolve().parent
repo,main,out=arg.repo.resolve(),arg.native.resolve(),arg.output.resolve()
out.mkdir(parents=True,exist_ok=False)
sys.path.insert(0,str(repo/'verification/secondary'))
from recheck import need,read,write,sha,load_sources,build,rows
bin=shutil.which('lean')
need(bin,'run inside lake env')
opt=[bin,'-t0','-s65536']
env=dict(os.environ)
for var in ('LEAN_PATH','LEAN_SRC_PATH'):
    env[var]=os.pathsep.join(str(Path(p).resolve()) for p in env.get(var,'').split(os.pathsep) if p)
env['LEAN_PATH']=str(out)+os.pathsep+env['LEAN_PATH']
version=subprocess.check_output([bin,'--version'],env=env).decode().strip()
need(version==read(main/'version.txt').strip() and '4.36.0,' in version,'compiler')
checks={'WeightedGrowth','Further','LocalEquivalence','FieldBoundary'}
def run(mod,compile=False):
    print(mod,flush=True)
    with (out/(mod+'.txt')).open('wb') as log:
        subprocess.run(opt+(['-o',mod+'.olean'] if compile else [])+[mod+'.lean'],cwd=out,env=env,
            check=True,stdout=log,stderr=subprocess.STDOUT)
    t=read(out/(mod+'.txt'))
    need(not re.search(r'(sorryAx|error:|warning:|PANIC)',t),mod)
    return t
digests={}
for line in read(main/'objects.sha256').splitlines():
    h,f=line.split('  ')
    if '/joint/' not in f:continue
    shutil.copyfile(main/f,out/Path(f).name)
    digests[Path(f).name]=h
def validate():
    for f,h in digests.items():need(sha((out/f).read_bytes())==h,f)
validate()
imports=set()
for mod in ['LocalEquivalence','FieldBoundary']:
    f=mod+'.lean'
    shutil.copyfile(here/f,out/f)
    code=read(out/f)
    imports.update(re.findall(r'^import (Mathlib\.[\w.]+)',code,re.M))
    output=run(mod,True)
    reports=[l for l in output.splitlines() if l.startswith("'") and 'axioms' in l]
    need(len(reports)==code.count('#print axioms ')>0 and
        all(x.endswith('[propext, Classical.choice, Quot.sound]') for x in reports),'axioms')
    for name in [f,mod+'.olean']:digests[name]=sha((out/name).read_bytes())
write(out/'objects-and-sources.sha256',''.join(h+'  '+n+'\n' for n,h in sorted(digests.items())))
old=read(main/'joint-probe.lean')
two=read(repo/'verification/secondary/joint.lean')
load='  let (loc, _r3) ← readModuleData "LocalEquivalence.olean"\n  let (edge, _r4) ← readModuleData "FieldBoundary.olean"\n'
old=''.join('import '+s+'\n' for s in sorted(imports) if 'import '+s+'\n' not in old)+old
old=old.replace('  let both := data.constants ++ added.constants',load+'  let both := data.constants ++ added.constants ++ loc.constants ++ edge.constants')
two=two.replace('  let libs := data.imports ++ (more.imports.filter',load+'  let libs := data.imports ++ ((more.imports ++ loc.imports ++ edge.imports).filter')
two=two.replace('let both := data.constants ++ more.constants','let both := data.constants ++ more.constants ++ loc.constants ++ edge.constants')
for mod,t in [('CheckNative',old),('CheckSecond',two)]:
    need(not checks.intersection(re.findall(r'^import ([\w.]+)',t,re.M)),'unexpected preload')
    t=t.replace(' + {added.constants.size} constants',' + {added.constants.size} + {loc.constants.size} + {edge.constants.size} constants').replace(' + {more.constants.size} constants',' + {more.constants.size} + {loc.constants.size} + {edge.constants.size} constants')
    write(out/(mod+'.lean'),t)
raw=run('CheckNative')
first=rows(raw)
prev=rows(read(main/'joint-kernel.txt'))
need(set(prev).issubset(first),'lost original declarations')
refs=[s[2:].split('\t') for s in raw.splitlines() if s.startswith('E|')]
ok={name for k,name in first if k in 'DT'}
need(all(a in ok and b in ok for a,b in refs),'external reference into excluded declarations')
checker=out/'checker'
files=load_sources(arg.source,checker)
env['LEAN_PATH']=str(checker)+os.pathsep+env['LEAN_PATH']
build(opt,env,checker,files,out)
second=rows(run('CheckSecond'))
validate()
need(first==second,'ledger mismatch')
extra=sorted(set(first)-set(prev))
need(all(k in 'TD' for k,n in extra),'unexpected exclusion')
for nm in ['LocalEquivalence.matrix413','FieldBoundary.test','FieldBoundary.noPair','FieldBoundary.field_not_fg']:
    need(('T',nm) in extra,'missing '+nm)
write(out/'extra-declarations.tsv','kind\tname\n'+''.join(k+'\t'+n+'\n' for k,n in extra))
report=dict(compiler=version,match=first==second,total=len(first),replayed=len(ok),
  skipped=len(first)-len(ok),theorems=sum(k=='T' for k,n in first),
  supplementary=len(extra),supplementary_theorems=sum(k=='T' for k,n in extra),references=len(refs))
print(report)
write(out/'summary.json',json.dumps(report,indent=2)+'\n')
