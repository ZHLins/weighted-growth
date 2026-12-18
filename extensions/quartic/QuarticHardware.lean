import Thin

namespace FastLaw.TM
open WG.Tape WG.Input WG.Multi WG.Valid

namespace Motion

/-- Pay for all tapes and all configurations by a fixed factor of the
head radius. This preserves the degree of the original space bound. -/
theorem capacity_linear (p : Op) {L : ℕ} (pos : 1 ≤ L) :
    (cap p + 1)*3^(2*width p*(2*L+1)) ≤ 2^(stretch p * L) := by
  have a : cap p+1 + 2*(2*width p*(2*L+1)) ≤ stretch p * L := by
    calc
      _ ≤ (cap p+1)*L + 2*(2*width p*(3*L)) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by unfold stretch; ring
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) a)
  rw [pow_add (2:ℕ) (cap p+1),pow_mul (2:ℕ) 2]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) _)

theorem Safe.linear_facts {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {L : ℕ}
    (h : Safe p hw z b L) (pos : 1 ≤ L) : Facts p hw z b (stretch p * L) := by
  have le : L ≤ stretch p * L := Nat.le_mul_of_pos_left _ (by unfold stretch;omega)
  have tape : width p * (2*L+1) ≤ stretch p * L := by
    calc
      _ ≤ width p * (3*L) := Nat.mul_le_mul_left _ (by omega)
      _ = (width p * 3)*L := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold stretch; omega)
  obtain ⟨f,c⟩ := h.cells
  obtain ⟨n,lt,out,stop,early⟩ := h.first_halt
  exact ⟨guard_finite _,⟨h.mono le,f,c.trans tape⟩,(h.mono le).support,occupied,
    n,lt.le.trans (capacity_linear p pos),out,stop,early⟩

end Motion

/-- Passing to a fixed single tape preserves the same degree as well,
including visits at all times and all initially occupied input cells. -/
theorem hardware_degree {ι : Type} {x : ι → Bits} {y : ι → Bool} {p : Op} {L : ι → ℕ}
    {C k : ℕ} (pos : 0 < k) (c : ∀ i, L i ≤ C*((x i).length+1)^k)
    (r : ∀ i, BRun (L i) p (init (digits (x i))) (init [y i])) :
    let q := Op.seq (.pop 1) p
    ∃ (hw : 1 < width q) (D : ℕ), 0 < D ∧ FiniteGuard q ∧
    ∀ i, Motion.Facts q hw (x i) (y i) (D*((x i).length+1)^k) ∧
      ST.Facts q hw (x i) (y i) (D*((x i).length+1)^k) ∧ Accounted q hw (x i) := by
  intro q
  have e : 1 < width q := Nat.le_max_left 2 _
  have a (i : ι) : Motion.Safe q e (x i) (y i) ((12+C)*((x i).length+1)^k) := by
    have d : (x i).length+1 ≤ ((x i).length+1)^k := Nat.le_self_pow pos.ne' _
    have h := c i
    exact (r i).hardware.mono (by rw [add_mul]; omega)
  refine ⟨e,4*(Motion.stretch q*(12+C))+5,by omega,guard_finite _,fun i => ?_⟩
  have one : 1 ≤ ((x i).length+1)^k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have f := (a i).linear_facts (Nat.mul_pos (by omega) one)
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc (Motion.stretch q)]
  exact ⟨f.mono (by omega),(ST.total f).mono (by omega),ST.mem_used q e _⟩

theorem quartic_of_all_shown {p : Op} {C : ℕ}
    (h : ∀ z : Bits, ∃ y : Bool,
      BRun (C*fourth z) p (init (digits z)) (init [y]) ∧ (y = true ↔ Accepts z)) :
    let q := Op.seq (.pop 1) p
    ∃ (hw : 1 < width q) (D : ℕ), 0 < D ∧ FiniteGuard q ∧
      ∀ z : Bits, ∃ b : Bool, Motion.Facts q hw z b (D*fourth z) ∧
        ST.Facts q hw z b (D*fourth z) ∧ Accounted q hw z ∧ (b = true ↔ Accepts z) := by
  choose y r ok using h
  obtain ⟨e,D,pos,g,m⟩ := hardware_degree (x:=id) (y:=y) (C:=C) (k:=4)
    (L:=fun z => C*fourth z) (by decide) (fun _ => le_rfl) r
  exact ⟨e,D,pos,g,fun z => ⟨y z,(m z).1,(m z).2.1,(m z).2.2,ok z⟩⟩

theorem quartic_of_all
    (h : ∃ (p : Op) (C : ℕ), ∀ z : Bits, ∃ y : Bool,
      BRun (C*fourth z) p (init (digits z)) (init [y]) ∧ (y = true ↔ Accepts z)) :
    ∃ (q : Op) (hw : 1 < width q) (C : ℕ), 0 < C ∧ FiniteGuard q ∧
      ∀ z : Bits, ∃ b : Bool, Motion.Facts q hw z b (C*fourth z) ∧
        ST.Facts q hw z b (C*fourth z) ∧ Accounted q hw z ∧ (b = true ↔ Accepts z) := by
  obtain ⟨p,C,a⟩ := h
  exact ⟨.seq (.pop 1) p,quartic_of_all_shown a⟩

#print axioms Motion.capacity_linear
#print axioms Motion.Safe.linear_facts
#print axioms hardware_degree
#print axioms quartic_of_all_shown
#print axioms quartic_of_all
end FastLaw.TM
