import HWPoly

namespace FastLaw.TM.Motion

open WG.Tape WG.Input WG.Multi WG.Valid

/-- Cells are distinguished by both tape and physical coordinate.
Count the nonblank input region as well as the head positions at
arbitrary times, including the initial and stationary halting states. -/
def used (p : Op) (hw : 1 < width p) (z : Bits) : Set (Fin (width p) × ℤ) :=
  {a | (a.1.val = 0 ∧ 0 ≤ a.2 ∧ a.2 < (z.length : ℤ)) ∨
       ∃ n : ℕ, head (guarded p hw) (first p z) a.1 n = a.2}

variable {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {L : ℕ}

/-- Left index zero is the cell immediately before the origin. -/
def atPosition (a : Track) (x : ℤ) :=
  if x < 0 then a.left (-x-1).toNat else a.right x.toNat

theorem initial_region (j : Fin (width p)) (x : ℤ) :
    atPosition ((first p z).tapes j) x ≠ none ↔
    j.val = 0 ∧ 0 ≤ x ∧ x < (z.length : ℤ) := by
  unfold atPosition
  split
  · change none ≠ (none : Option Bool) ↔ _
    exact ⟨fun h => (h rfl).elim,fun h => by omega⟩
  change (init z j.val)[x.toNat]? ≠ none ↔ _
  rw [Ne,List.getElem?_eq_none_iff]
  by_cases h : j.val = 0
  · rw [h,show init z 0 = z by simp [init,put]]
    omega
  rw [show init z j.val = [] by simp [init,put,h],List.length_nil]
  omega

theorem mem_used (j : Fin (width p)) (x : ℤ) :
    (j,x) ∈ used p hw z ↔
      atPosition ((first p z).tapes j) x ≠ none ∨
      ∃ n, head (guarded p hw) (first p z) j n = x := by
  rw [initial_region]
  rfl

def Cells (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (L : ℕ) : Prop :=
  Safe p hw z b L ∧ (used p hw z).Finite ∧ (used p hw z).ncard ≤ L

theorem Safe.cells (h : Safe p hw z b L) :
    (used p hw z).Finite ∧ (used p hw z).ncard ≤ width p * (2*L+1) := by
  let frame := (Finset.univ : Finset (Fin (width p))) ×ˢ Finset.Icc (-(L : ℤ)) L
  have bound : used p hw z ⊆ (↑frame : Set (Fin (width p) × ℤ)) := by
    rintro ⟨j,x⟩ hx
    simp only [frame,Finset.mem_coe,Finset.mem_product,Finset.mem_univ,Finset.mem_Icc,true_and]
    change (j.val = 0 ∧ 0 ≤ x ∧ x < (z.length : ℤ)) ∨
      (∃ n : ℕ, head (guarded p hw) (first p z) j n = x) at hx
    rcases hx with ⟨_,lo,hi⟩ | ⟨n,rfl⟩
    · have := h.1
      omega
    exact h.2.2 j n
  refine ⟨frame.finite_toSet.subset bound, (Set.ncard_le_ncard bound frame.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset,show frame.card = _ from Finset.card_product _ _,
      Finset.card_fin,Int.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Safe.total {K : ℕ} (h : Safe p hw z b ((z.length+2)^K)) :
    Cells p hw z b ((z.length+2)^(K+3*width p)) := by
  have pos : 0 < (z.length+2)^K := by positivity
  refine ⟨h.mono (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)),
    h.cells.1,h.cells.2.trans ?_⟩
  rw [pow_add]
  calc
    _ ≤ width p * (3 * (z.length+2)^K) := Nat.mul_le_mul_left _ (by omega)
    _ = (z.length+2)^K * (3 * width p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))

theorem uniform_cells {ι : Type} {x : ι → Bits} {y : ι → Bool} {P : ι → ℕ}
    (c : Small (fun i => (x i).length) P)
    (r : ∀ i, BRun (P i) p (init (digits (x i))) (init [y i])) :
    ∃ (q : Op) (e : 1 < width q) (k : ℕ), 0 < k ∧ FiniteGuard q ∧
      ∀ i, Cells q e (x i) (y i) (((x i).length+2)^k) := by
  obtain ⟨q,e,k,pk,fin,s⟩ := uniform c r
  exact ⟨q,e,k+3*width q,by omega,fin,fun i => (s i).total⟩

#print axioms initial_region
#print axioms mem_used
#print axioms Safe.cells
#print axioms Safe.total
#print axioms uniform_cells
end FastLaw.TM.Motion
