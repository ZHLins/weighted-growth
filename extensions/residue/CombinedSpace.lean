import SpaceBits
import ReachSpace

/-!
The stack, four matrix registers, two outer matrix indices and a modulus
counter are the charged data. The two reachability calls are sequential and
use the same stack. The generator family, law and enumeration are parameters
of this model. No cost for assembling those parameters, doing arithmetic,
or simulating a tape machine is inferred from this accounting.
-/
namespace FastLaw.Residue
open TM (Case)
open Hom (Mat)

variable {m : ℕ} [NeZero m]

theorem eval_bound (i : Case) (hm : m ≤ limit i)
    (e : Pairs (Mat (ZMod m) i.d)) (X : Mat (ZMod m) i.d) :
    ∃ h, Eval (gen i m) e (6*i.d^3) (.start X) (reach (gen i m) (6*i.d^3) X) h ∧
      h ≤ 6*i.d^3+1 ∧
      h*frameBits i.a (Fintype.card (Mat (ZMod m) i.d)) + (6*i.d^3).size ≤
      7*(i.bits.length+1)^4 := by
  obtain ⟨h, run, depth, cost⟩ := eval_space (gen i m) e (6*i.d^3) X
  exact ⟨h, run, depth, cost.trans (stack_size i hm)⟩

def outerBits (i : Case) (m : ℕ) [NeZero m] :=
  4*(i.d^2*m.size) + 2*(Fintype.card (Mat (ZMod m) i.d)).size + (limit i).size

def programmeBits (i : Case) (m : ℕ) [NeZero m] :=
  stackBits i.a (Fintype.card (Mat (ZMod m) i.d)) (6*i.d^3) + outerBits i m

theorem outer_size (i : Case) (hm : m ≤ limit i) :
    outerBits i m ≤ 12*(i.bits.length+1)^3 := by
  have dd : i.d ≤ i.bits.length + 1 :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
      (by rw [pow_two]; exact i.square.trans (Nat.le_succ _))
  have mat : i.d^2*m.size ≤ (i.bits.length+1)^3 := by
    apply (matrix_bits i hm).trans
    rw [show (3:ℕ) = 2+1 by decide, pow_succ]
    exact Nat.mul_le_mul_left _ dd
  have ord := (matrix_index_size i.d m i.hd).trans mat
  have modulus : (limit i).size ≤ 6*(i.bits.length+1)^3 := by
    apply (modulus_size_length i (le_refl _)).trans
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ dd).trans
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  unfold outerBits
  omega

theorem programme_size (i : Case) (hm : m ≤ limit i) :
    programmeBits i m ≤ 19*(i.bits.length+1)^4 := by
  have h := stack_size i hm
  have t := outer_size i hm
  have g : (i.bits.length+1)^3 ≤ (i.bits.length+1)^4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  unfold programmeBits
  omega

/-- The sequential pair of tests admits a common allocation for the larger
of the two actual stack heights, together with the saved outer data. -/
theorem pair_eval_bound (i : Case) (hm : m ≤ limit i)
    (e : Pairs (Mat (ZMod m) i.d)) (X Y : Mat (ZMod m) i.d) :
    ∃ h g, Eval (gen i m) e (6*i.d^3) (.start X) (reach (gen i m) (6*i.d^3) X) h ∧
      Eval (gen i m) e (6*i.d^3) (.start Y) (reach (gen i m) (6*i.d^3) Y) g ∧
      max h g ≤ 6*i.d^3+1 ∧
      max h g * frameBits i.a (Fintype.card (Mat (ZMod m) i.d)) +
        (6*i.d^3).size + outerBits i m ≤ 19*(i.bits.length+1)^4 := by
  obtain ⟨h, rx, hx, _⟩ := eval_space (gen i m) e (6*i.d^3) X
  obtain ⟨g, ry, hy, _⟩ := eval_space (gen i m) e (6*i.d^3) Y
  have bound := max_le hx hy
  refine ⟨h, g, rx, ry, bound, ?_⟩
  exact le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _) _) (programme_size i hm)

#print axioms eval_bound
#print axioms outer_size
#print axioms programme_size
#print axioms pair_eval_bound

end FastLaw.Residue
