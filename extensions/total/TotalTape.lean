import GuardDevices
import Validation

namespace FastLaw.TM
open WG.Tape WG.Valid WG.Input

def FiniteGuard (p : Op) : Prop :=
  Finite (WG.Multi.Table (cap p) (WG.Multi.width p)) ∧
  Finite (WG.Single.Control (cap p) (WG.Multi.width p)) ∧
  Finite (Option (WG.Single.Cell (WG.Multi.width p))) ∧
  Function.Injective (WG.Single.letter (WG.Multi.width p))

theorem guard_finite (p : Op) : FiniteGuard p :=
  ⟨WG.Multi.finiteTables _ _,WG.Single.finiteControl _ _,WG.Single.finiteAlphabet _,
    WG.Single.letter_injective p⟩

theorem compiled {ι : Type} {b : ι → ℕ} {x : ι → Bits} {y : ι → Bool}
    (size : ∀ i, (x i).length ≤ b i)
    (run : Raw b (fun i => digits (x i)) (fun i => [y i])) :
    (∀ i j, x i = x j → y i = y j) ∧
    ∃ (p : Op) (hw : 1 < WG.Multi.width p) (k : ℕ), 0 < k ∧ FiniteGuard p ∧
      ∀ i, Guarded p hw (x i) (y i) ((b i+2)^k) := by
  obtain ⟨p,t,small,h⟩ := run
  have r (i : ι) : Runs p (init (digits (x i))) (init [y i]) (t i) := rawPass (h i)
  constructor
  · intro i j e
    have u := r i
    rw [e] at u
    exact uniqueTop u (r j)
  · have total := small.add ((Small.self b).add (Small.num b 1))
    obtain ⟨k,le⟩ := (Small.num b 478).mul (total.pow 2)
    refine ⟨.seq (.pop 1) p,Nat.le_max_left 2 _,k+1,Nat.succ_pos _,guard_finite _,?_⟩
    intro i
    have len : (x i).length+1 ≤ t i+(b i+1) :=
      (Nat.succ_le_succ (size i)).trans (Nat.le_add_left ..)
    apply (guard_sim_tight (r i) (Nat.le_add_right _ _) len).mono
    exact (le i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

/-- The validator alone has polynomial running time on all strings,
regardless of the numeric value of the purported dimension. -/
theorem polynomial_validator :
    ∃ (p : Op) (hw : 1 < WG.Multi.width p) (k : ℕ), 0 < k ∧ FiniteGuard p ∧
      ∀ z : Bits, Guarded p hw z (valid z) ((z.length+2)^k) ∧
        (valid z = true ↔ Legal z) := by
  have r : Raw List.length (fun z => digits z) (fun z => [valid z]) :=
    validate_all.2.trans ⟨Case.emit,_,Small.num _ 8,fun z => Case.emit_pass (valid z)⟩
  obtain ⟨p,hw,k,hk,fin,q⟩ := (compiled (x:=id) (y:=valid) (fun _ => le_rfl) r).2
  exact ⟨p,hw,k,hk,fin,fun z => ⟨q z, valid_iff _⟩⟩

namespace Task

def bad (z : Bits) (h : ¬Legal z) : TM.Task := ⟨z,false,Or.inl ⟨h,rfl⟩⟩
def good (i : Case) : TM.Task := ⟨i.bits,Hom.answer i.A,Or.inr ⟨i,rfl,rfl⟩⟩

theorem exists_input (v : Bits) : ∃ t : TM.Task, t.z = v := by
  by_cases h : Legal v
  · obtain ⟨d,hd,a,ha,A,rfl⟩ := h
    exact ⟨good ⟨d,a,hd,ha,A⟩,rfl⟩
  exact ⟨bad v h,rfl⟩

theorem clocks :
    (∀ i j : TM.Task, i.z = j.z → i.y = j.y) ∧
    ∃ (p : Op) (hw : 1 < WG.Multi.width p) (k : ℕ), 0 < k ∧ FiniteGuard p ∧
      ∀ t : TM.Task, Guarded p hw t.z t.y ((t.cost+2)^k) :=
  compiled (x:=z) (y:=y) (fun t => (Nat.le_succ _).trans t.size) raw_run

theorem journal (i : Case) : Hom.answer i.A = true ↔ WG.Journal.Subexp i.A :=
  (Hom.homogeneous i.A i.hd i.ha).1.trans (WG.Journal.real_ball_iff i.A).symm

theorem meaning (t : TM.Task) :
    t.y = true ↔ ∃ i : Case, t.z = i.bits ∧ WG.Journal.Subexp i.A := by
  constructor
  · intro h
    rcases t.spec with ⟨_,e⟩ | ⟨i,e,g⟩
    · simp [e] at h
    exact ⟨i,e,(journal i).mp (g.symm.trans h)⟩
  · rintro ⟨i,e,g⟩
    exact (clocks.1 t (good i) e).trans ((journal i).mpr g)

theorem bad_cost (v : Bits) (h : ¬ Legal v) : (bad v h).cost = v.length+1 := by
  have hv : valid v = false := Bool.eq_false_iff.mpr (fun e => h ((valid_iff _).mp e))
  simp only [cost,bad,hv,Bool.false_eq_true,ite_false]

theorem padded (s k : ℕ) : (s+1+2)^k ≤ (s+2)^(2*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) k

def bound (k s : ℕ) := 2^(k*((s/10)*Nat.sqrt (s/10)))*(s+2)^k

theorem uniform (t : TM.Task) {k : ℕ} (hk : 0 < k) :
    (t.cost+2)^k ≤ bound (2*k) t.z.length := by
  rcases t.spec with invalid|⟨i,e,_⟩
  · have h : valid t.z = false := Bool.eq_false_iff.mpr
      (fun a => invalid.1 ((valid_iff _).mp a))
    unfold cost
    rw [ite_eq_right (by simp [h])]
    exact (padded _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [cost_legal e, e]
    apply (i.credit_power k).trans
    have dim : i.d^3 ≤ i.bits.length/10 * Nat.sqrt (i.bits.length/10) := by
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul i.square_tenth (Nat.le_sqrt.mpr i.square_tenth)
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dim))
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms compiled
#print axioms polynomial_validator
#print axioms clocks
#print axioms meaning
#print axioms uniform
end Task
end FastLaw.TM
