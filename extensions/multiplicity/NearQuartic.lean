import Collision
import PairMoment
import HeavyPairs
import DyadicSum
import CharZeroLength
import DepthSize

/- A fully finite argument with a logarithmic loss. No prime distribution
   theorem or analytic estimate for the multiplication table is required. -/
namespace LawBound
open Finset Constants
variable {d n : ℕ}

/-- An explicit sum over distinct orders. -/
theorem distinct_quartic (h : 2*n ≤ d) :
    n^4 ≤ 2 * 10^18 * (∑ t ∈ orders d, t.totient) * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with e|hn
  · simp [e]
  let W := ∑ a ∈ boxPairs n, a.1.totient * a.2.totient
  let R := ∑ t ∈ orders d, t.totient
  let L := Nat.log 2 n + 1
  have mass : n^4 ≤ 10^9 * W :=
    (heavy_pairs n).trans (Nat.mul_le_mul_right _ (by decide : 967458816 ≤ 10^9))
  have col : (∑ t ∈ orders d, (repCount n t)^2) ≤ 2*n*(n*L) :=
    (collision n (orders d)).trans (Nat.mul_le_mul_left _ (dyadic_sum n))
  have moment : W^2 ≤ R*(n^2*(2*n*(n*L))) :=
    (pair_moment h).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ col))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^4)
  calc
    n^4 * n^4 = (n^4)^2 := by ring
    _ ≤ (10^9 * W)^2 := Nat.pow_le_pow_left mass 2
    _ = (10^9)^2 * W^2 := mul_pow _ _ _
    _ ≤ (10^9)^2 * (R*(n^2*(2*n*(n*L)))) := Nat.mul_le_mul_left _ moment
    _ = n^4 * (2 * 10^18 * R * L) := by ring

/-- The multiplicity gain alone is nearly quartic as well. -/
theorem quartic_gain (h : 4*n ≤ d) :
    2 * 10^18 * (∑ t ∈ orders d, t.totient) * (Nat.log 2 n + 1) + n^4 ≤
      2 * 10^18 * (∑ t ∈ orders d, t.totient * depth d t) * (Nat.log 2 n + 1) := by
  have m := extra_half (d:=d) (h:=2*n) (by omega)
  have a := Nat.mul_le_mul_right (Nat.log 2 n + 1) (Nat.mul_le_mul_left (2*10^18) m)
  rw [mul_add (2*10^18 : ℕ), add_mul] at a
  exact (Nat.add_le_add_left (distinct_quartic (d:=2*n) le_rfl) _).trans a

variable {K : Type} [Field K] [CharZero K] {ι : Type*} {u v : List ι}

theorem near_quartic (hd : 2 ≤ d) (law : Common K d u v) (hne : u ≠ v)
    (h : 2*n ≤ d) : n^4 ≤ 10^18 * u.length * (Nat.log 2 n + 1) := by
  have a := (charZero_length hd law hne).1
  have b := depth_compare d
  have c : 2 * (∑ t ∈ orders d, t.totient) ≤ u.length := by omega
  refine (distinct_quartic h).trans (Nat.mul_le_mul_right _ ?_)
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ c

theorem quartic_dimension (hd : 2 ≤ d) (law : Common K d u v) (hne : u ≠ v) :
    d^4 ≤ 10^20 * u.length * (Nat.log 2 d + 1) := by
  have h := near_quartic hd law hne (Nat.mul_div_le d 2)
  have l := Nat.log_mono_right (b:=2) (Nat.div_le_self d 2)
  calc
    d^4 ≤ (3*(d/2))^4 := Nat.pow_le_pow_left (by omega) 4
    _ = 3^4*(d/2)^4 := mul_pow _ _ _
    _ ≤ 3^4*(10^18*u.length*(Nat.log 2 (d/2) + 1)) := Nat.mul_le_mul_left _ h
    _ = 3^4*10^18*u.length*(Nat.log 2 (d/2) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_le_succ l)

#check distinct_quartic
#check quartic_gain
#check near_quartic
#check quartic_dimension
#print axioms distinct_quartic
#print axioms quartic_gain
#print axioms near_quartic
#print axioms quartic_dimension
end LawBound
