"""Check the committed dependency graph. With --installed, also check local Git trees."""
from pathlib import Path
import argparse, hashlib, json, subprocess, tomllib, re
root=Path(__file__).resolve().parent.parent
def check(ok,msg):
    if not ok: raise SystemExit('FAILED: '+msg)
def read(p):return p.read_text(encoding='utf-8')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--installed',action='store_true')
args=parser.parse_args()
manifest=root/'lake-manifest.json'
cfg=tomllib.loads(read(root/'lakefile.toml'))
m=json.loads(read(manifest))
check(read(root/'lean-toolchain').strip()=='leanprover/lean4:v4.36.0','toolchain')
check(sha(manifest)=='02ec3306da0e1ae0aa3bdfc7e980abe0a4c81af5509e955fe38d1ef545fb545d','manifest digest')
check(cfg['name']==m['name']=='weightedGrowth' and cfg['fixedToolchain'] is m['fixedToolchain'] is True,'root')
check(len(cfg['require'])==1 and len(m['packages'])==9,'package count')
dep=cfg['require'][0]
md=m['packages'][0]
check(dep['name']==md['name']=='mathlib' and dep['git']==md['url'] and dep['rev']==md['inputRev']==md['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842','mathlib revision')
check(len(set(x['name'] for x in m['packages']))==9,'duplicate package')
for i,x in enumerate(m['packages']):
    name=x['name']
    check(x['type']=='git' and re.fullmatch('[0-9a-f]{40}',x['rev']) and x['inherited']==(i!=0),name)
    if args.installed:
        folder=root/m['packagesDir']/name
        check((folder/'.git').exists(),name+' missing checkout')
        def git(*a):
            return subprocess.check_output(['git','-C',str(folder),*a],text=True).strip()
        check(git('rev-parse','HEAD')==x['rev'],name+' HEAD')
        check(not git('status','--porcelain','--untracked-files=no'),name+' tracked changes')
        if i==0:
            upstream=folder/'lake-manifest.json'
            check(sha(upstream)=='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5' or
                  hashlib.sha256(read(upstream).encode()).hexdigest()=='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5','upstream manifest')
            check(m['packages'][1:]==[dict(p,inherited=True) for p in json.loads(read(upstream))['packages']],'inherited entries')
    print(name,x['rev'])
print('Lock and tracked checkout revisions verified.' if args.installed else 'Lock metadata verified. No checkouts or proof terms checked.')

