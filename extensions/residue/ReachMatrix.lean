import CombinedSpace
import ReachTime

namespace FastLaw.Residue

open Hom (Mat)
open TM (Case)

variable {m d : ℕ} [NeZero m]

/-- A concrete row-major base-m enumeration. The first coordinate in
each row is the least significant digit. -/
def radix (d m : ℕ) [NeZero m] :
    Mat (ZMod m) d ≃ Fin (Fintype.card (Mat (ZMod m) d)) := by
  let row : (Fin d → ZMod m) ≃ Fin (m^d) :=
    (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv m).symm.toEquiv).trans finFunctionFinEquiv
  let whole : (Fin d → Fin d → ZMod m) ≃ Fin ((m^d)^d) :=
    (Equiv.arrowCongr (Equiv.refl _) row).trans finFunctionFinEquiv
  exact (Matrix.of.symm.trans whole).trans (finCongr (by rw [matrix_count,pow_two,pow_mul]))

theorem radix_val (X : Mat (ZMod m) d) :
    (radix d m X).val = ∑ i : Fin d, (∑ j : Fin d, (X i j).val * m^j.val) * (m^d)^i.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

theorem radix_entry (t : Fin (Fintype.card (Mat (ZMod m) d))) (i j : Fin d) :
    ((radix d m).symm t i j).val = ((t.val / (m^d)^i.val % (m^d)) / m^j.val) % m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

def matrixPairs (d m : ℕ) [NeZero m] : Pairs (Mat (ZMod m) d) :=
  pairIndex (radix d m).symm

def walk (i : Case) (m : ℕ) [NeZero m] (X : Mat (ZMod m) i.d) (n : ℕ) :
    State i.a (Mat (ZMod m) i.d) :=
  (step (gen i m) (matrixPairs i.d m) (6*i.d^3))^[n] (.run (.start X) [])

theorem walk_room (i : Case) (X : Mat (ZMod m) i.d) (n : ℕ) :
    Room (6*i.d^3) (walk i m X n) :=
  (solve (gen i m) (matrixPairs i.d m) (6*i.d^3) X).2 n

def walkLimit (i : Case) := 3*2^(7*(i.bits.length+1)^4)

/-- Uniform across the moduli in range. Each instruction is a step of
the abstract stack machine, with multiplication and lookup as primitives. -/
theorem walk_time (i : Case) (hm : m ≤ limit i) (X : Mat (ZMod m) i.d) :
    ∃ n < walkLimit i, walk i m X n = .ret (reach (gen i m) (6*i.d^3) X) [] := by
  obtain ⟨n,h,r⟩ := step_time (gen i m) (matrixPairs i.d m) (6*i.d^3) X
  exact ⟨n,h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (stack_size i hm))),r⟩

theorem walk_cutoff (i : Case) (hm : m ≤ limit i) (X : Mat (ZMod m) i.d) :
    walk i m X (walkLimit i) = .ret (reach (gen i m) (6*i.d^3) X) [] := by
  obtain ⟨n,h,r⟩ := walk_time i hm X
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h.le
  unfold walk at r ⊢
  rw [hl,Nat.add_comm n,Function.iterate_add_apply,r]
  clear hl
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem walk_iff (i : Case) (hm : m ≤ limit i) (X : Mat (ZMod m) i.d) :
    walk i m X (walkLimit i) = .ret true [] ↔
      ∃ u : List (Fin i.a), u ≠ [] ∧ u.length ≤ 2^(6*i.d^3) ∧ (u.map (gen i m)).prod = X := by
  rw [walk_cutoff i hm,State.ret.injEq,and_iff_left rfl,reach_iff]

/-- A uniform allocation for the three finite-control modes and data bits. -/
def walkCode (i : Case) (hm : m ≤ limit i) :
    {s : State i.a (Mat (ZMod m) i.d) // Room (6*i.d^3) s} ↪
      Option Bool × (Fin (7*(i.bits.length+1)^4) → Bool) := by
  let w := stackBits i.a (Fintype.card (Mat (ZMod m) i.d)) (6*i.d^3)
  let code : (Fin w → Bool) ↪ Fin (2^w) :=
    finTwoEquiv.symm.toEmbedding.arrowCongrRight.trans finFunctionFinEquiv.toEmbedding
  let widen := code.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (stack_size i hm)))
  let toBits := widen.trans
    (finFunctionFinEquiv.symm.toEmbedding.trans finTwoEquiv.toEmbedding.arrowCongrRight)
  exact (stateCode (radix i.d m).symm i.a (6*i.d^3)).trans
    ((Function.Embedding.refl _).prodMap toBits)

theorem walkCode_injective (i : Case) (hm : m ≤ limit i) :
    Function.Injective (walkCode i hm) := (walkCode i hm).injective

#print axioms radix_val
#print axioms radix_entry
#print axioms walk_room
#print axioms walk_time
#print axioms walk_cutoff
#print axioms walk_iff
#print axioms walkCode_injective

end FastLaw.Residue
