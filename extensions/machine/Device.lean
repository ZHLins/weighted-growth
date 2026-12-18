import TotalC

/-!
Simulation of a fixed binary stack program by the two tape models.
The stack program and its running-time certificate are explicit inputs.
No existence assertion about a faster matrix decision program is used.
-/

namespace FastLaw.TM
open WG.Tape

/-- Finite transition tables for the multitape machine and finite control
and alphabet for its single-tape simulation, all fixed by the program. -/
def Hardware (p : Op) : Prop :=
  Finite (WG.Multi.Table (WG.Multi.size p) (WG.Multi.width p)) ∧
  Finite (WG.Single.Control (WG.Multi.size p) (WG.Multi.width p)) ∧
  Finite (Option (WG.Single.Cell (WG.Multi.width p))) ∧
  Function.Injective (WG.Single.letter (WG.Multi.width p))

theorem hardware (p : Op) : Hardware p :=
  ⟨WG.Multi.finiteTables _ _,WG.Single.finiteControl _ _,
    WG.Single.finiteAlphabet _,WG.Single.letter_injective p⟩

def Observed (p : Op) (u : Bits) (b : Bool) (M S : ℕ) : Prop :=
  (∃ t ≤ M, WG.Multi.run (WG.Multi.machine p) t (WG.Multi.boot p (init u)) =
    WG.Multi.stopped p (init [b])) ∧
  (∃ t ≤ S, (WG.Single.run (WG.Multi.machine p) t (WG.Single.start p u)).q =
    .done b)

/-- This also covers the empty input, for which the initial sweep still
visits a cell. -/
theorem simulation_time {s n T : ℕ} (len : s+1 ≤ T) (hn : n ≤ T) :
    WG.Single.time n s ≤ 22*T^2 := by
  have pos : 1 ≤ T := by omega
  have sq : 1 ≤ T^2 := Nat.pow_pos pos
  have m : max 1 s ≤ T := by omega
  unfold WG.Single.time WG.Single.budget
  calc
    _ ≤ 2*T * (2*(T+2*T)+4*T) + T^2 + T^2 := by
      apply Nat.add_le_add _ sq
      apply Nat.add_le_add _ sq
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem observe {p : Op} {u : Bits} {b : Bool} {T n M S : ℕ}
    (r : Runs p (init u) (init [b]) n) (hn : n ≤ T) (len : u.length+1 ≤ T)
    (multi : 2*T ≤ M) (single : 22*T^2 ≤ S) : Observed p u b M S :=
  ⟨⟨2*n,(Nat.mul_le_mul_left 2 hn).trans multi,WG.Multi.simulate r⟩,
    ⟨WG.Single.time n u.length,(simulation_time len hn).trans single,WG.Single.binary r⟩⟩

variable {ι : Type*}

/-- An arbitrary family of bit strings and Boolean observations. Input
length is included in the budget to allow a full single-tape sweep. -/
theorem devices (p : Op) (f : ι → Bits) (g : ι → Bool) (T : ι → ℕ)
    (len : ∀ i, (f i).length+1 ≤ T i)
    (h : ∀ i, ∃ n ≤ T i, Runs p (init (f i)) (init [g i]) n) :
    Hardware p ∧ ∀ i, Observed p (f i) (g i) (2*T i) (22*(T i)^2) := by
  refine ⟨hardware p,fun i => ?_⟩
  obtain ⟨n,hn,r⟩ := h i
  exact observe r hn (len i) le_rfl le_rfl

/-- For a stack program with a very small declared running time, the
extra input-length term need only be charged to the single tape. -/
theorem arbitrary_devices (p : Op) (f : ι → Bits) (g : ι → Bool) (T : ι → ℕ)
    (h : ∀ i, ∃ n ≤ T i, Runs p (init (f i)) (init [g i]) n) :
    Hardware p ∧ ∀ i, Observed p (f i) (g i) (2*T i)
      (22*(max (T i) ((f i).length+1))^2) := by
  refine ⟨hardware p,fun i => ?_⟩
  obtain ⟨n,hn,r⟩ := h i
  exact ⟨⟨2*n,Nat.mul_le_mul_left 2 hn,WG.Multi.simulate r⟩,
    ⟨_,simulation_time (le_max_right _ _) (hn.trans (le_max_left _ _)),WG.Single.binary r⟩⟩

theorem pass_devices (p : Op) (f : ι → Bits) (g : ι → Bool) (T : ι → ℕ)
    (h : ∀ i, Pass p (f i) [g i] (T i)) :
    Hardware p ∧ ∀ i, Observed p (f i) (g i) (2*T i)
      (22*(max (T i) ((f i).length+1))^2) := by
  apply arbitrary_devices
  intro i
  exact ⟨T i,le_rfl,by simpa only [List.append_nil] using h i []⟩

def budget (c k d s : ℕ) := 2^(c*d^3)*(s+1)^k

theorem budget_length (c k d s : ℕ) (hk : 1 ≤ k) : s+1 ≤ budget c k d s := by
  have le : s+1 ≤ (s+1)^k := by simpa using Nat.pow_le_pow_right (Nat.succ_pos s) hk
  exact le.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem multi_budget (c k d s : ℕ) (hd : 0 < d) :
    2*budget c k d s ≤ budget (c+1) k d s := by
  unfold budget
  rw [← mul_assoc,← pow_succ']
  have pos := pow_pos hd 3
  apply Nat.mul_le_mul_right
  rw [add_mul,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem single_budget (c k d s : ℕ) (hd : 0 < d) :
    22*(budget c k d s)^2 ≤ budget (2*c+5) (2*k) d s := by
  unfold budget
  rw [mul_pow,← pow_mul,← pow_mul,show k*2 = 2*k by omega,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ (show 22 ≤ 2^5 by decide)).trans
  rw [← pow_add,add_mul,mul_assoc 2 c,mul_comm (c*d^3) 2]
  have pos := pow_pos hd 3
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- In particular an overhead exponent of six is valid. The simulation
itself requires only five additional powers of two per parameter cube. -/
theorem parameter_observe {p : Op} {u : Bits} {b : Bool} {c k d t : ℕ}
    (hk : 1 ≤ k) (hd : 0 < d) (ht : 5 ≤ t)
    (r : ∃ n ≤ budget c k d u.length, Runs p (init u) (init [b]) n) :
    Observed p u b (budget (c+1) k d u.length) (budget (2*c+t) (2*k) d u.length) := by
  obtain ⟨n,hn,h⟩ := r
  refine observe h hn (budget_length c k d u.length hk) (multi_budget c k d u.length hd)
    ((single_budget c k d u.length hd).trans ?_)
  unfold budget
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)))

theorem parameter_devices (p : Op) (f : ι → Bits) (g : ι → Bool) (D : ι → ℕ) (c k : ℕ)
    (hk : 1 ≤ k) (hd : ∀ i, 0 < D i)
    (h : ∀ i, ∃ n ≤ budget c k (D i) (f i).length, Runs p (init (f i)) (init [g i]) n) :
    Hardware p ∧ ∀ i, Observed p (f i) (g i)
      (budget (c+1) k (D i) (f i).length) (budget (2*c+6) (2*k) (D i) (f i).length) :=
  ⟨hardware p,fun i => parameter_observe hk (hd i) (by decide) (h i)⟩

open WG.EndToEnd WG.MachineC

def MatrixRuns (p : Op) (c k : ℕ) : Prop :=
  ∀ d a : ℕ, ∀ A : Fin a → Matrix (Fin d) (Fin d) ℚ, 0 < d → 0 < a →
    let u := inputBits d (input A)
    ∃ n ≤ budget c k d u.length, Runs p (init u) (init [Hom.answer A]) n

def MatrixDevices (p : Op) (c k : ℕ) : Prop :=
  Hardware p ∧ ∀ d a : ℕ, ∀ A : Fin a → Matrix (Fin d) (Fin d) ℚ, 0 < d → 0 < a →
    let u := inputBits d (input A)
    Observed p u (Hom.answer A) (budget (c+1) k d u.length)
      (budget (2*c+6) (2*k) d u.length) ∧
    (Hom.answer A = true ↔ Slow A) ∧ (Hom.answer A = false ↔ WG.Public.Free A) ∧
    (Hom.answer A = true ↔ Holds A (pair d).1 (pair d).2)

/-- Conditional compiler theorem. The same given p serves every dimension. -/
theorem matrix_devices (p : Op) (c k : ℕ) (hk : 1 ≤ k) (h : MatrixRuns p c k) :
    MatrixDevices p c k := by
  refine ⟨hardware p,?_⟩
  intro d a A hd ha u
  obtain ⟨slow,free,_⟩ := Hom.homogeneous A hd ha
  exact ⟨parameter_observe hk hd (by decide) (h d a A hd ha),slow,free,Hom.answer_equiv A hd⟩

#print Hardware
#print Observed
#print budget
#print MatrixRuns
#print MatrixDevices
#print axioms hardware
#print axioms simulation_time
#print axioms observe
#print axioms devices
#print axioms arbitrary_devices
#print axioms pass_devices
#print axioms budget_length
#print axioms multi_budget
#print axioms single_budget
#print axioms parameter_observe
#print axioms parameter_devices
#print axioms matrix_devices
end FastLaw.TM
