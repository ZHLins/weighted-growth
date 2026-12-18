"""From a Lake environment run
python -B extensions/structured/verify.py . native-results extended-results
after verification/native.py native-results --keep-olean.
Use an unused output directory. The optional --source is the same as for
verification/secondary/recheck.py. With --prior DIR, reuse the 305 supplementary
objects in a prior 307-module check only after matching archived object and
source digests and query outputs. Omit --prior to rebuild them.
"""
from pathlib import Path
import argparse,os,re,sys,shutil,subprocess,json
a=argparse.ArgumentParser()
for arg in ['repo','native','out']: a.add_argument(arg,type=Path)
a.add_argument('--source',type=Path)
a.add_argument('--prior',type=Path)
args=a.parse_args()
repo,main,out=[p.resolve() for p in (args.repo,args.native,args.out)]
here=Path(__file__).resolve().parent
sys.path.insert(0,str(repo/'verification/secondary'))
from recheck import need,read,write,sha,load_sources,build,rows
out.mkdir(parents=True,exist_ok=False)
lean=shutil.which('lean')
need(lean,'run under lake env')
env=dict(os.environ)
for v in ('LEAN_PATH','LEAN_SRC_PATH'):
    env[v]=os.pathsep.join(str(Path(x).resolve()) for x in env.get(v,'').split(os.pathsep) if x)
env['LEAN_PATH']=str(out)+os.pathsep+env['LEAN_PATH']
c=[lean,'-t0','-s65536']
version=subprocess.check_output([lean,'--version'],env=env).decode().strip()
need(version==read(main/'version.txt').strip() and '4.36.0,' in version,'compiler')
mods=['WeightedGrowth','Further','LocalEquivalence','FieldBoundary','ConstantBounds',
      'InfiniteConstants','LocalCriterion','RestrictScalars','TorsionObstruction',
      'FieldCriterion','AffineReal','AffineSeparation','FiniteBalls','RealBoundary',
      'RealTwo','FreeReal','Threshold','EqualityQueries','PrimeWindow','PrimeExample'] + ['RunPolynomial', 'BlockLaw', 'CyclotomicCount', 'FieldBlock', 'RunPolynomialLength', 'RunPolynomialCertificates', 'CyclotomicExact', 'RecoverValue', 'AllOrders', 'ShiftLaw', 'RunPolynomialTail', 'RationalLength','PrimeProducts','JordanMoves','JordanRead','MultipleRoots','JordanSlow','FullLength'] + ['Budget', 'TowerMoves', 'TowerSlow', 'TowerRead', 'OrderSum', 'OrderCertificates', 'DepthCompare', 'TowerBound', 'TransferLaw', 'CharZeroLength', 'CubicGain','DepthSize','BoxPairs','Collision','PairMoment','DyadicSum','HeavyPairs','NearQuartic']
mods+= ['ShortPower', 'ExpUpper', 'ShortC', 'PathTest', 'LocalGrowth', 'AllDimensions', 'GoodWords', 'SquareFree', 'WordAction', 'LocalAction', 'InfiniteBound', 'BinaryCore', 'BinaryAction', 'BinaryBound', 'FCSubgroup', 'Cheap', 'FCRate', 'FCLarge', 'LampGroup', 'LampFinite', 'LampCount', 'LampRate', 'FiniteSpace', 'EverySpace', 'Characterization']
mods+= ['Stable', 'QuadStable', 'QuadSyntax', 'BudgetPower', 'BudgetLower', 'LiftBudget', 'Prices', 'PrimitiveAuto', 'OrbitAuto', 'Periods', 'PrimeOrbit', 'RatioLower', 'SharpRatio', 'UnitChain', 'UnitCount', 'OrbitCard', 'RootAction', 'OrbitMeet', 'Commute', 'SharpPower', 'Once', 'FastC', 'Charges', 'HeightFloor', 'LeastOrder', 'Affine', 'Scaling', 'ReducedOrder', 'MinorHeight']
# Homogeneous test
mods+= 'BiDegree HomSpace HomSelect HomTransfer HomBasis Gram GramBits GramInputs Direction Bareiss BareissGram Table RewordStep TableBounds WordCost GramChoice TraceC EntryPrice SetupC WorkPrice TotalC'.split()
mods+= 'Device Cost DimTape Control Loop Pairing Iter Branch Unary Choose AddTape Length Multiply SubTape DivTape FixedBits BinTape GcdTape ZCode Signed Collection GridTape MatrixCode TableTape MatrixOps Ask Front Dimension ReadTape InputFields Integral Queue Enqueue Selection InputMatrices PairTest Finish MachineTime'.split()
mods+= 'EatBits GoodInput BodyCheck SizeFloor GuardDevices BoundedField Validation TotalTape AllInputs ZeroSize WidthBarrier'.split()
mods+= 'Interpolate ShearDef ShearCore Shears ShearSlow BoxSize BoxCost SmallMod HalfReach ReachSpace ReachCode ReachStep ReachState ReachTime SpaceBits CombinedSpace Snapshot ReachMatrix ResidueLaw ModTest ModDecision ScanCost AnyDegree'.split()
mods+= 'HWRun HWPath HWBasic HWCompile HWGuard HWPoly HWBlank HWCapacity HWCells HWOccupied HWTime ModCode ModArith ModSlice ModDecode LawExponent LawTape LeafTape ModBounds ModParam TreeCode TreeTape GameTree GameTape SpaceDispatch SearchProblem SearchSound SearchKeys SearchStep SearchCompiler MultiSpace STFixed STCycle STSafe STTotal PolySpace'.split()
mods+= 'Thin SlimGame Lin VPair VScan VRead VUnary VBudget VGrid VBinDiv VBinSub VBin VGcd VSigned VExponent VValidate VOps VMod VLaw VDraw VLeaf VParam VWiden SlimKeys SlimStep CounterTree CounterGame CounterBasis CounterCompile SlimCompiler QuarticHardware QuarticRoute QuarticDispatch QuarticSpace CounterWitness CounterProof RootWitness WalkTime WalkTimeHW WalkTimeBound WalkTimeSum WalkTimeDeep WalkTimeJoint WalkCells LocalCut LocalTest CutCover LocalFinite'.split()
mods+='Bridge BridgeSelect BridgeRank BridgeTest BridgeFuel RowCover Seed SeedLaw SeedTest Prune Fourier Observe'.split()
mods+='Central Silent DetectFree ActionProof LocalAlgebra MonoRows SparseTest Residual'.split()
mods+='GenericRows Hidden ProjectiveCut ProjectiveSpan ProjectiveRecover CompressedCut BlockTensor'.split()
orig=repo/'audit'
expected={}
for ln in read(main/'inputs.sha256').splitlines():
    h,name=ln.split('  ')
    need(sha((repo/name).read_bytes())==h,'native input '+name)
for ln in read(main/'objects.sha256').splitlines():
    h,name=ln.split('  ')
    if '/joint/' in name:
        f=Path(name).name
        shutil.copyfile(main/name,out/f)
        expected[f]=h
def check():
    for f,h in expected.items():need(sha((out/f).read_bytes())==h,'hash '+f)
check()
def run(m,compile=False):
    print(m,flush=True)
    with (out/(m+'.txt')).open('wb') as log:
        subprocess.run(c+(['-o',m+'.olean'] if compile else [])+[m+'.lean'],
          cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    t=read(out/(m+'.txt'))
    need(not re.search(r'(sorryAx|error:|warning:|PANIC)',t),m)
    return t
imports=set()
ax=[]
archive=repo/'extensions/central/records'
prior_hashes={name:h for h,name in (l.split('  ') for l in read(archive/'objects-and-sources.sha256').splitlines())}
if args.prior:
    need(read(args.prior/'objects-and-sources.sha256')==read(archive/'objects-and-sources.sha256'),'prior manifest')
    for f,h in prior_hashes.items():
        need(sha((args.prior/f).read_bytes())==h,'prior '+f)
    for f,h in expected.items():
        need(h==prior_hashes[f],'prior core '+f)

for i,m in enumerate(mods[2:],2):
    file=m+'.lean'
    shutil.copyfile((orig if i<4 else repo/'extensions' if i<20 else repo/'extensions/length' if i<38 else repo/'extensions/multiplicity' if i<56 else repo/'extensions/unbounded' if i<81 else repo/'extensions/period' if i<131 else repo/'extensions/machine' if i<169 else repo/'extensions/total' if i<180 else repo/'extensions/residue' if i<203 else repo/'extensions/space' if i<239 else repo/'extensions/quartic' if i<287 else repo/'extensions/rank' if i<299 else repo/'extensions/central' if i<307 else here)/file,out/file)
    s=read(out/file)
    expected[file]=sha((out/file).read_bytes())
    for module in re.findall(r'^import ([\w.]+)',s,re.M):
        if module.startswith('Mathlib.'):imports.add(module)
        else:need(module in mods[:i],module)
    if i<307 and args.prior:
        need(prior_hashes[file]==expected[file], 'source '+m)
        obj=m+'.olean'
        shutil.copyfile(args.prior/obj,out/obj)
        need(sha((out/obj).read_bytes())==prior_hashes[obj], 'object '+m)
        record=m+'.txt'
        base=archive if i>=299 else repo/'extensions/rank/records' if i>=287 else repo/'extensions/quartic/records' if i>=239 else repo/'extensions/space/records' if i>=203 else repo/'extensions/residue/records' if i>=180 else repo/'extensions/total/records' if i>=169 else repo/'extensions/machine/records' if i>=131 else repo/'extensions/period/records' if i>=81 else repo/'extensions/unbounded/records' if i>=56 else repo/'extensions/multiplicity/records' if i>=38 else repo/'extensions/length/records' if i>=20 else repo/'extensions/records' if i>=4 else orig/'extra'
        need(read(args.prior/record)==read(base/record),'queries '+m)
        shutil.copyfile(args.prior/record,out/record)
        t=read(out/record)
        need(not re.search(r'(sorryAx|error:|warning:|PANIC)',t),m)
    else:
        t=run(m,True)
    expected[m+'.olean']=sha((out/(m+'.olean')).read_bytes())
    reports=[l for l in t.splitlines() if l.startswith("'") and 'axioms' in l]
    need(len(reports)==s.count('#print axioms ')>0 and
      all(x.endswith(('[propext, Classical.choice, Quot.sound]','[propext, Quot.sound]','[propext]','[Quot.sound]')) or
          x.endswith('does not depend on any axioms') for x in reports),'axioms '+m)
    ax.extend(reports)
write(out/'axioms.txt','\n'.join(ax)+'\n')
write(out/'objects-and-sources.sha256',''.join(h+'  '+n+'\n' for n,h in sorted(expected.items())))
check()
for mode in ['CheckNative','CheckSecond']:
    p=read(orig/'extra'/(mode+'.lean'))
    second=mode=='CheckSecond'
    if not second:
        p=''.join('import '+s+'\n' for s in sorted(imports) if 'import '+s+'\n' not in p)+p
    names=['data','more' if second else 'added','loc','edge']+['ext'+str(i) for i in range(4,len(mods))]
    additions=''.join('  let ('+names[i]+', _regionExt'+str(i)+') ← readModuleData "'+m+'.olean"\n'
       for i,m in enumerate(mods) if i>=4)
    a=p.index('  let (edge,')
    i=p.index('\n',a)+1
    p=p[:i]+additions+p[i:]
    p=p.replace('set_option maxHeartbeats 0 in','set_option maxRecDepth 16384 in\nset_option maxHeartbeats 0 in')
    if second:
        clause=' && '.join('i.module != \x60'+m for m in mods)
        libs='  let libs := data.imports ++ (('+' ++ '.join(n+'.imports' for n in names[1:])+').filter fun i => '+clause+')'
        p=re.sub('^  let libs := .*$',lambda _:libs,p,flags=re.M)
    p=re.sub('^  let both := .*$',lambda _:'  let both := '+' ++ '.join(n+'.constants' for n in names),p,flags=re.M)
    p=re.sub('^  logInfo m!"modules: .*$',lambda _:'  logInfo m!"modules: '+' + '.join('{'+n+'.constants.size}' for n in names)+' constants"',p,flags=re.M)
    need(not set(mods).intersection(re.findall(r'^import ([\w.]+)',p,re.M)),'preload')
    need(all(p.count('readModuleData "'+m+'.olean"')==1 for m in mods),'load')
    write(out/(mode+'.lean'),p)
raw=run('CheckNative')
one=rows(raw)
old=rows(read(archive/'CheckNative.txt'))
need(set(old).issubset(one),'missing baseline')
refs=[s[2:].split('\t') for s in raw.splitlines() if s.startswith('E|')]
ok={name for k,name in one if k in 'DT'}
need(all(a in ok and b in ok for a,b in refs),'dependency on excluded entry')
checker=out/'checker'
files=load_sources(args.source,checker)
env['LEAN_PATH']=str(checker)+os.pathsep+env['LEAN_PATH']
build(c,env,checker,files,out)
two=rows(run('CheckSecond'))
check()
need(one==two,'different ledgers')
extra=sorted(set(one)-set(old))
compiler_helpers=set()
need(all(k in 'TD' for k,n in extra),'unexpected helper')
for n in ['Hidden.prune','Hidden.sparse_iff','Projective.observed','Projective.prune','Projective.certify','Projective.recover','Compressed.exclude','BlockTensor.no_free']:
    need(('T','FastLaw.TM.'+n) in extra,n)
write(out/'new-declarations.tsv','kind\tname\n'+''.join(k+'\t'+n+'\n' for k,n in extra))
results=dict(compiler=version,modules=mods,match=True,reused_objects=307 if args.prior else 2,total=len(one),replayed=len(ok),
    skipped=len(one)-len(ok),theorems=sum(k=='T' for k,n in one),
    new=len(extra),new_replayed=sum(k in 'TD' for k,n in extra),
    new_excluded=sorted(n for k,n in compiler_helpers),
    new_theorems=sum(k=='T' for k,n in extra),supplement_queries=len(ax),
    distinct_references=len({tuple(v) for v in refs}))
print(results)
write(out/'summary.json',json.dumps(results,indent=2)+'\n')
