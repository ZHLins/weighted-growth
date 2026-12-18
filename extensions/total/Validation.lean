import BoundedField
import SizeFloor

namespace FastLaw.TM
open WG.Tape WG.Valid

theorem Case.legal (i : Case) : Legal i.bits := ⟨i.d,i.hd,i.a,i.ha,i.A,rfl⟩
theorem Case.dimField_eq (i : Case) : dimField i.bits = i.d := by
  change WG.Bin.val (eat ((WG.Input.digits (WG.Bin.digits i.d) ++
    WG.Input.digits i.body) ++ [true])).1 = i.d
  rw [List.append_assoc,eat_ok,WG.Bin.digits_val]

theorem dimField_le (z : Bits) (h : valid z = true) : dimField z ≤ z.length := by
  obtain ⟨d,hd,a,ha,A,rfl⟩ := (valid_iff z).mp h
  let i : Case := ⟨d,a,hd,ha,A⟩
  change dimField i.bits ≤ i.bits.length
  rw [i.dimField_eq]
  exact (Nat.le_mul_of_pos_right _ i.hd).trans i.square

theorem F.validate {ι : Type} {b : ι → ℕ} {x u : ι → Bits} (a : F b x u) :
    F b x (fun i => [valid (u i)]) := by
  have test : F b x (fun i => [decide (dimField (u i) ≤ (u i).length)]) :=
    a.header.fitsField a.length
  apply test.ite
  · let I := {i // decide (dimField (u i) ≤ (u i).length) = true}
    have sub := a.sub (fun i : I => i.val)
    exact sub.validateSmall (Small.mono sub.dst fun i => of_decide_eq_true i.property)
  · let I := {i // decide (dimField (u i) ≤ (u i).length) = false}
    apply (F.const (a.src.sub (fun i : I => i.val)) [false]).congr
    intro i
    have h : ¬ dimField (u i.val) ≤ (u i.val).length := of_decide_eq_false i.property
    exact congrArg (fun r => [r]) (Bool.eq_false_iff.mpr (fun e => h (dimField_le _ e))).symm

theorem validate_all : F List.length (id : Bits → Bits) (fun z => [valid z]) :=
  (F.refl (show Fits List.length (id : Bits → Bits) from Small.self _)).validate

/-- The semantic cases only index guarantees. The input is always the raw
bit string. No parse witness or validity bit is on the input tape. -/
structure Task where
  z : Bits
  y : Bool
  spec : (¬ Legal z ∧ y = false) ∨ ∃ i : Case, z = i.bits ∧ y = Hom.answer i.A

namespace Task

def cost (t : Task) : ℕ :=
  if valid t.z then 2^((dimField t.z)^3)*(t.z.length+1) else t.z.length+1

theorem size (t : Task) : t.z.length+1 ≤ t.cost := by
  unfold cost
  split
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · exact le_rfl

theorem cost_legal {t : Task} {i : Case} (e : t.z = i.bits) : t.cost = i.credit := by
  unfold cost
  rw [e,(valid_iff _).mpr i.legal,i.dimField_eq]
  rfl

theorem witness (t : Task) (h : valid t.z = true) :
    ∃ i : Case, t.z = i.bits ∧ t.y = Hom.answer i.A :=
  t.spec.resolve_left (fun q => q.1 ((valid_iff _).mp h))

theorem no (t : Task) (h : valid t.z = false) : t.y = false := by
  rcases t.spec with bad|⟨i,eq,_⟩
  · exact bad.2
  rw [eq,(valid_iff _).mpr i.legal] at h
  contradiction

theorem precheck : F cost z (fun t => [valid t.z]) := by
  have len : Fits cost z := (Small.self cost).mono fun t => (Nat.le_succ _).trans t.size
  exact (F.refl len).validate

theorem dispatch : F cost z (fun t => [t.y]) := by
  apply precheck.ite
  · let I := {t : Task // valid t.z = true}
    have all (a : I) := a.val.witness a.property
    choose f e g using all
    have eq : (fun a : I => a.val.cost) = fun a => (f a).credit :=
      funext fun a => cost_legal (e a)
    have ez : (fun a : I => a.val.z) = fun a => (f a).bits := funext e
    rw [eq,ez]
    exact (Case.decide_bits.sub f).congr fun a => congrArg (fun r => [r]) (g a).symm
  · let I := {t : Task // valid t.z = false}
    apply (F.const (precheck.src.sub (fun i : I => i.val)) [false]).congr
    intro i
    exact congrArg (fun r => [r]) (i.val.no i.property).symm

theorem raw_run : Raw cost (fun t => WG.Input.digits t.z) (fun t => [t.y]) :=
  dispatch.2.trans ⟨Case.emit,_,Small.num _ 8,fun t => Case.emit_pass t.y⟩

#print axioms dimField_le
#print axioms F.validate
#print axioms validate_all
#print axioms dispatch
#print axioms raw_run
end Task
end FastLaw.TM
