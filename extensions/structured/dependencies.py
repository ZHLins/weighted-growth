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
    assert index[root] in 'TD'
    paths={root:[root]}
    todo=deque([root])
    while todo:
        a=todo.popleft()
        for b in sorted(graph[a]):
            if b not in paths:
                paths[b]=paths[a]+[b]
                todo.append(b)
    return paths
machine='FastLaw.TM.Case.full_time'
tm=lambda names:['FastLaw.TM.'+q for q in names.split()]
whole='FastLaw.TM.all_inputs'
validator='FastLaw.TM.polynomial_validator'
bx=lambda names:['FastLaw.Box.'+q for q in names.split()]
rs=lambda names:['FastLaw.Residue.'+q for q in names.split()]
decision='FastLaw.Residue.decision'
space='FastLaw.TM.poly_space'
rat='FastLaw.TM.rational_space'
stack='FastLaw.TM.Search.all_strings'
quartic='FastLaw.TM.quartic_space'
sharp='FastLaw.TM.quartic_sharp'
cut='FastLaw.TM.LocalCut.growth_test'
checks={
    'FastLaw.TM.Hidden.prune':tm('Hidden.no_free Hidden.transport_injective Hidden.sparse_all Hidden.transfer Hidden.product_form GenericRows.no_free MonoRows.quad_spec LocalCut.cut'),
    'FastLaw.TM.Hidden.sparse_iff':tm('Hidden.transfer MonoRows.quad_spec'),
    'FastLaw.TM.Projective.prune':tm('Projective.exclude Projective.forget Detect.delimiter LocalCut.cut'),
    'FastLaw.TM.Projective.observed':tm('LocalCut.lift_free'),
    'FastLaw.TM.Projective.certify':tm('Projective.test Projective.proportional Projective.orbit Stable.finite Projective.forget'),
    'FastLaw.TM.Projective.recover':tm('Projective.ratio Projective.rescale'),
    'FastLaw.TM.Compressed.exclude':tm('Compressed.model Compressed.factor Compressed.finite Stable.finite Projective.exclude'),
    'FastLaw.TM.BlockTensor.no_free':tm('BlockTensor.kronecker BlockTensor.combine BlockTensor.common BlockTensor.code_injective BlockTensor.collision GenericRows.no_free Detect.delimiter'),
    'FastLaw.TM.Detect.central_growth':tm('Detect.growth Detect.decomposition Detect.pull_free Detect.push_free Detect.delimiter Detect.model_factors Detect.model_observes Detect.reads_central Detect.factors_action Stable.induced Stable.output Central.commute Central.central LocalCut.cut_strong')+['WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.TM.MonoRows.prune':tm('MonoRows.no_free MonoRows.sparse_all MonoRows.quad_spec MonoRows.swap_after MonoRows.cycle Seed.Cap.start LocalCut.cut'),
    'FastLaw.TM.Central.largest':tm('Central.mem_core Central.central'),
    'FastLaw.TM.Stable.finite':tm('Stable.stopped Stable.first_stop Stable.largest'),
    'FastLaw.TM.Residual.finite_test':tm('Residual.test_cap Residual.transfer Residual.linear_entry Seed.Cap.start'),
    'FastLaw.TM.Observe.growth':tm('Observe.readout Observe.word Observe.small_table Seed.transfer Seed.Cap.run Bridge.Charts.rank LocalCut.free_iff_test')+['WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.TM.Fourier.rank_samples':tm('Fourier.rank_pool Fourier.rank Fourier.independent Fourier.orthogonal'),
    'FastLaw.TM.Bridge.quick_correct':tm('Bridge.check_correct Bridge.Cap.reduced_eq LocalCut.growth_test')+['WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.TM.Bridge.comparison_bound':tm('Bridge.small_rank_probes Bridge.factor Bridge.endpoints Bridge.combine_rank'),
    'FastLaw.TM.Seed.growth':tm('Seed.transfer Seed.vary Seed.lower Seed.small_table Seed.Cap.run Seed.close Bridge.Charts.rank Bridge.charts_of_split LocalCut.free_iff_test')+['WG.Public.matrix','WG.Journal.real_ball_iff','FastLaw.Hom.reject_iff'],
    'FastLaw.TM.Seed.prune':tm('Seed.linear_spec Seed.commute_all LocalCut.cut_strong LocalCut.retained_lift'),
    quartic:tm('Quartic fourth Slim.canonical Slim.correct Slim.compiler Slim.key_length Slim.stack_size Case.stack_bound Case.grid_thin Case.grid_big Search.Game.linear_compile Search.Game.counter_build Search.Game.counter_guesses Search.LTree.segment Search.LTree.exec Case.smallLeaf V.widen Case.localLeaf Case.localMatrix V.zmlaw V.zmmul V.binaryPeriod V.binaryGcd V.binaryProd V.drawMatrix V.scan V.validate validate_fourth hardware_degree Motion.Safe.linear_facts Motion.first_visit Motion.capacity_linear Motion.used ST.mem_used ST.total ST.clock')+['WG.Public.matrix','WG.Journal.real_ball_iff','WG.Valid.valid_iff'],
    'FastLaw.TM.rational_quartic':tm('quartic_space accepts_case')+['WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.TM.Slim.correct':tm('Slim.top_iff Slim.request_iff Slim.via Slim.triplet draw_onto Case.mod_onto')+rs('reach_succ hit_complete hit_sound pair_iff small_mod walk_cutoff'),
    'FastLaw.TM.Slim.compiler':tm('Slim.sized Slim.initial_step Slim.inner_step Case.smallLeaf Case.localLimit V.binaryPeriod V.widen V.zmlaw V.zmPower V.zmCompact V.drawMatrix V.zmreduce V.scan'),
    'FastLaw.TM.quartic_and_time':tm('Slim.realize Slim.compiler Slim.Devices.lower Slim.Devices.no_poly Slim.Devices.eighth Slim.Devices.fourth_lower Slim.Devices.nested Slim.Devices.request Slim.factor_family Slim.witness Slim.Devices.from_trace Search.Game.charge_many Search.Game.charge_and Search.Delay.multi Search.Delay.single Search.Game.failed_search'),
    sharp:tm('accepts_case Search.canonical quartic_and_time matching_space count_lower Motion.in_count ST.in_count ST.packed_at Motion.capacity_linear Motion.first_visit Slim.realize Slim.compiler Slim.correct Slim.stack_size Case.stack_bound Search.LTree.segment validate_fourth ST.total ST.mem_used Slim.witness Slim.Devices.fourth_lower Slim.Devices.request Search.Delay.multi Search.Delay.single')+['WG.Public.matrix','WG.Journal.real_ball_iff'],
    cut:tm('LocalCut.finite_test LocalCut.free_iff_test LocalCut.lift_failure LocalCut.lift_free LocalCut.cut_strong LocalCut.compress LocalCut.slice_law LocalCut.extend_one LocalCut.probe_spec LocalCut.slice_entry')+['FastLaw.Hom.selected','FastLaw.Hom.lower_degree','FastLaw.Hom.reject_iff','WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.TM.LocalCut.size':tm('LocalCut.probe_spec')+['FastLaw.Hom.selected'],
    rat:tm('poly_space accepts_case')+['WG.Public.matrix','WG.Journal.real_ball_iff','WG.Valid.uniqueTop'],
    space:tm('multi_space lift_space Both Motion.Facts Motion.uniform_facts Motion.Safe.facts Motion.Safe.first_halt Motion.occupied Motion.used ST.raw_input ST.mem_used ST.total ST.clock ST.trans ST.step ST.run ST.convert ST.cycle Search.all_strings'),
    'FastLaw.TM.multi_space':tm('Motion.uniform_facts Motion.capacity_clock Motion.Safe.first_time Motion.Safe.cells Motion.Safe.support Motion.guard_track Motion.compile_route BRun.hardware Search.all_strings'),
    'FastLaw.TM.ST.total':tm('ST.convert ST.clock ST.Safe.cells ST.duration ST.cycle ST.trans ST.step ST.run Motion.Safe.small'),
    'FastLaw.TM.Motion.Safe.first_halt':tm('Motion.Safe.first_time Motion.Safe.small'),
    stack:tm('Search.canonical space_dispatch Dispatch.all_runs Dispatch.correct Dispatch.keep_check validate_all F.validate Search.correct Search.compiler Search.Game.compile Search.Game.build Search.Game.guess Search.Tree.exec Search.Tree.segment BRun.of_runs Search.initial_step Search.inner_step Case.payLeaf F.zmlaw Case.payMod F.drawMatrix')+['WG.Public.matrix','WG.Journal.real_ball_iff','WG.Valid.valid_iff'],
    'FastLaw.TM.Search.correct':tm('Search.request_iff Search.top_iff Search.via Search.triplet draw_onto Case.mod_onto')+rs('reach_succ hit_complete hit_sound pair_iff small_mod walk_cutoff'),
    'FastLaw.TM.Search.compiler':tm('Search.sized Search.initial_step Search.inner_step Search.read_pair F.zmlaw F.zmmul F.zmreduce F.binaryPeriod F.binaryLCM F.drawMatrix F.takeBits F.dropBits Case.payLeaf Case.payMatrix Case.payEntry Case.payMod Case.payLimit'),
    'FastLaw.TM.Search.Game.compile':tm('Search.Game.build Search.Game.one_step Search.Game.handlers Search.Tree.exec Search.Tree.segment Search.on_node Search.on_return Search.on_leaf Search.on_final'),
    'FastLaw.TM.Case.payLeaf':tm('Case.payMatrix Case.paySafe F.zmreduce F.zmeq')+rs('reach_zero'),
    'FastLaw.TM.F.zmlaw':tm('F.binaryPeriod F.zmmul F.zmeq')+rs('Four.program_run'),
    'FastLaw.Box.large_yes':bx('same lower many grid_bound independent rich shear_mem binary slow shear_law short_input')+['FastLaw.Hom.basis_spec','WG.Public.matrix'],
    'FastLaw.Box.no_poly_list':bx('large_yes exceeds')+tm('cells'),
    'FastLaw.Box.explicit_list':bx('lower')+tm('Visit.cells'),
    'FastLaw.Box.any_degree_visit':bx('any_degree any_grid common_room rich grid_bound')+tm('Visit.cells')+['LawBound.near_quartic','LawBound.charZero_length'],
    'FastLaw.Box.common_grid':bx('common_room any_grid'),
    decision:rs('verdict_false scan_iff testMod_iff hit_sound hit_complete sound pair_iff small_mod compact_bad_iff Four.program_run walk_iff step_time reach_iff')+['FastLaw.eval_safe','FastLaw.N_tight','FastLaw.Hom.representatives','WG.Public.matrix','WG.Journal.real_ball_iff'],
    'FastLaw.Residue.snapshot_injective':rs('programme_size stackCode stack_size'),
    'FastLaw.Residue.walkCode_injective':rs('stateCode stack_size'),
    'FastLaw.Residue.Four.linear_counts':rs('Four.program_counts')+['FastLaw.B_tight'],
    'FastLaw.Residue.no_poly_scan':rs('scan_exceeds box_scan decision scan_exact_cost')+bx('large_yes'),
    'FastLaw.Residue.scan_once':rs('scan_order'),
    'FastLaw.Residue.metered_verdict':rs('Meter.run_eq Meter.step_eq'),
    'FastLaw.Residue.verdict':rs('testMod inspectPair walk radix Four.program gen'),

    whole:tm('Task.clocks Task.dispatch Task.raw_run Task.uniform Task.accept Task.journal Task.meaning Task.bad_cost Task.padded F.validate F.validateSmall F.fitsField F.countFixed F.fieldUnary F.bodyCheck F.consumeQ F.goodCheck F.trimCheck F.eat F.binaryGcd Case.square_tenth Case.decide_bits Case.selection F.testPair F.ask F.tableReject Case.input_matrices guard_sim_tight guard_clocks compiled')+
      ['WG.Journal.real_ball_iff','WG.Valid.valid_iff','WG.Valid.answered','WG.Valid.uniqueTop','WG.Valid.singleRun','WG.Multi.simulate','WG.Public.matrix'],
    validator:tm('compiled validate_all F.validate F.fitsField F.countFixed F.binaryLess F.goodCheck F.bodyCheck F.binaryGcd guard_sim_tight')+['WG.Valid.valid_iff'],
    'FastLaw.TM.prec_witness_not_poly':tm('prec_pass_lower visit_width_lower zero_precision_threshold zero_size'),
    'FastLaw.TM.all_runs_width_lower':tm('Visit.transfer Visit.cells runs_output_unique visit_width_lower'),
    'FastLaw.TM.zero_answer':tm('zero_slow'),

    machine:tm('Case.fast_machine Case.compile_bits Case.raw_of_bits Case.decide_bits Case.construct_basis Case.read_seeds Case.input_matrices Case.selection Case.fit_track Case.tick Case.process Case.offspring Case.mult_ok Case.finish Case.Janswer Case.Jshort Case.Jwide Case.Jbits Case.prec Case.amount Case.law Case.cap F.ask F.tableReject F.tableStep F.nextCell F.gramPower F.testPair F.evalWord F.mmul F.allPairs F.zdiv F.binaryProd F.binaryDiv F.period F.capacity F.scan cycle_pass track_good track_basis matrix_devices simulation_time')+
      ['WG.Multi.simulate','WG.Single.binary','FastLaw.Hom.homogeneous','FastLaw.Hom.answer_equiv','FastLaw.Bareiss.safe_table','FastLaw.eval_safe','FastLaw.pair_scale_iff','WG.Public.matrix'],
    'FastLaw.TM.Case.decide_bits':tm('Case.finish Case.selection Case.input_matrices F.testPair F.ask F.scan'),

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
excluded_from_time=['WG.EndToEnd.full_time','WG.Valid.allStrings','FastLaw.Hom.total_bound','FastLaw.budgets']
extra_checks={decision:excluded_from_time+[machine,whole],
    'FastLaw.Residue.verdict':['FastLaw.Hom.basis','FastLaw.Hom.answer','FastLaw.N','FastLaw.pair',machine,whole]}
for root in [space,rat,stack,quartic,sharp,cut]:
    extra_checks[root]=excluded_from_time+[whole,machine,decision]+tm('Case.decide_bits Case.selection F.tableReject Case.construct_basis Task.clocks')+rs('snapshot_injective no_poly_scan')
for root in [quartic]: 
    extra_checks[root]+=tm('poly_space multi_space Search.all_strings Search.compiler Search.Game.compile Search.Tree.exec F.zmlaw Case.payLeaf')
for root,banned in extra_checks.items():
    assert set(banned).isdisjoint(tree(root)),(root,set(banned).intersection(tree(root)))
results={}
for name,targets in checks.items():
    reach=tree(name)
    assert all(t in reach for t in targets),(name,[t for t in targets if t not in reach])
    if name==validator:
        assert not set(tm('Case.decide_bits Case.selection F.testPair')).intersection(reach)
    if name in (machine,whole,validator):
        assert set(excluded_from_time).isdisjoint(reach),sorted(set(excluded_from_time).intersection(reach))
    if name in (whole,validator,machine,'FastLaw.theoremC','FastLaw.shortest','FastLaw.budgets','FastLaw.Hom.total_bound','FastLaw.Hom.homogeneous'):
        assert not {'FastLaw.reduced_degree','FastLaw.least_order_degree','FastLaw.exhaustive','WG.Short.certificate'}.intersection(reach)
    assert set(skip).isdisjoint(reach),(name,sorted(set(skip).intersection(reach)))
    results[name]=dict(declarations=len(reach),required={t:reach[t] for t in targets})
print(json.dumps(dict(roots=results,extra_absences=extra_checks,absent=skip,absent_from_machine=excluded_from_time,checked_exclusions_on=[machine,whole,validator],edge_count=sum(map(len,graph.values()))),indent=2))
