import Interpolate
import WidthBarrier
import HeightFloor

namespace FastLaw.Box
open Hom TM
variable {r : ℕ}

def instanceOf (r : ℕ) (h : 0 < r) (A : Fin 3 → Mat ℚ (r+r)) : Case :=
  ⟨r+r,3,Nat.add_pos_left h _,by decide,A⟩

theorem short_input (hr : 0 < r) (A : Fin 3 → Mat ℚ (r+r))
    (bin : ∀ k i j, A k i j = 0 ∨ A k i j = 1) :
    (instanceOf r hr A).bits.length ≤ 200*r^2 := by
  have mass : WG.Guard.totalSize A ≤ 3*((r+r)*((r+r)*2)) := by
    unfold WG.Guard.totalSize
    calc
      _ ≤ ∑ _ : Fin 3, ∑ _ : Fin (r+r), ∑ _ : Fin (r+r), 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        rcases bin i j k with t|t <;> rw [t] <;> decide
      _ = _ := by simp [Finset.sum_const,smul_eq_mul]
  change (WG.EndToEnd.inputBits (r+r) (WG.MachineC.input A)).length ≤ _
  rw [WG.Guard.total_exact]
  have sz : (r+r).size ≤ r+r := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]

theorem room (hr : 0 < r) : (r*r)*2^(4*r) ≤ degree (r+r) := by
  have low : ((r*r)*2^(4*r))*4 ≤ L (r+r) := by
    apply le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.lt_two_pow_self.le : r ≤ 2^r)
        (Nat.lt_two_pow_self.le : r ≤ 2^r))))
    apply le_trans _ (L_lower _)
    rw [show (4:ℕ) = 2^2 from rfl, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold degree
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr low
  omega

theorem many (hr : 0 < r) (A : Fin 3 → Mat ℚ (r+r))
    (p : Slot (r+r)) (q : Fin r × Fin r → Slot (r+r))
    (fill : ∀ u : Fin r × Fin r → Fin (2^(4*r)+1),
      ∃ X ∈ Subsemigroup.closure (Set.range A), coord X p = 1 ∧
      ∀ i, coord X (q i) = ((u i).val : ℚ))
    (xs : List (Mat ℚ (r+r))) (cover : Covers A (degree (r+r)) {x | x ∈ xs}) :
    2^(4*r^3) ≤ xs.length := by
  have m : Fintype.card (Fin r × Fin r) * 2^(4*r) ≤ degree (r+r) := by
    simpa using room hr
  have h := grid_bound A xs cover m p q fill
  rw [Fintype.card_prod,Fintype.card_fin] at h
  rw [show 4*r^3 = (4*r)*(r*r) by ring,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans h

/-- The input length is quadratic in r. This looser bound gives an explicit threshold. -/
theorem exceeds {s c k : ℕ} (hs : s ≤ 200*r^2) (hr : 0 < r)
    (large : max (c+2).size (k+1) + 10 ≤ r) :
    c*(s+1)^k + (2*s+1) < 2^(4*r^3) := by
  have upper : s+1 ≤ 2^(10*r) := by
    calc
      _ ≤ 2^8 * r^2 := by have := pow_pos hr 2; omega
      _ ≤ 2^8 * (2^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have le : c+2 ≤ 2^r := (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have pre : c*(s+1)^k + (2*s+1) ≤ (c+2)*(s+1)^(k+1) := by
    rw [Nat.add_mul c 2]
    have l : c*(s+1)^k ≤ c*(s+1)^(k+1) := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_succ k))
    have u : s+1 ≤ (s+1)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  refine lt_of_le_of_lt (pre.trans (Nat.mul_le_mul le (Nat.pow_le_pow_left upper _))) ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have x : r ≤ r^2 := Nat.le_self_pow (by decide) _
  have y : 10 ≤ r := by omega
  have z : k+1 ≤ r := by omega
  nlinarith [Nat.mul_le_mul_left (r^2) y, Nat.mul_le_mul_left r z]

#print axioms short_input
#print axioms room
#print axioms many
#print axioms exceeds
end FastLaw.Box
