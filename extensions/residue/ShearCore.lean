import ShearDef

namespace FastLaw.Box
open Fin.NatCast

theorem rotate_apply {r : ℕ} [NeZero r] (k : ℕ) (i : Fin r) :
    (finRotate r ^ k) i = i + (k : Fin r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih, Nat.cast_succ, add_assoc]

theorem rotate_start {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (finRotate r ^ i.val) ⟨0,hr⟩ = i := by
  let _ : NeZero r := ⟨hr.ne'⟩
  change (finRotate r ^ i.val) 0 = i
  rw [rotate_apply, zero_add]
  exact Fin.cast_val_eq_self _

theorem rotate_pow (r : ℕ) : finRotate r ^ r = 1 := by
  ext i
  let _ := i.neZero
  rw [rotate_apply, Fin.natCast_self, add_zero]
  rfl

#print axioms rotate_apply
#print axioms rotate_start
#print axioms rotate_pow
end FastLaw.Box
