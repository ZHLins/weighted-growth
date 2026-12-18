import MachineTime
import Mathlib.Data.Nat.Sqrt

namespace FastLaw.TM.Case

/-- Every denominator contributes at least one bit. This is the lower
bound for the two framed packets, including all matrix markers. -/
theorem length_floor (i : Case) :
    10*i.d*i.d*i.a + 2*i.d.size + 2*i.a + 4 ≤ i.bits.length := by
  rw [show 10*i.d*i.d*i.a + 2*i.d.size + 2*i.a + 4 =
    2*i.d.size + 2*i.a*(5*i.d*i.d+1) + 4 by ring]
  exact WG.Guard.min_total i.A

theorem square_tenth (i : Case) : i.d*i.d ≤ i.bits.length / 10 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
  have h := WG.Guard.min_header i.ha i.A
  change 2*i.d.size + 10*i.d*i.d + 6 ≤ i.bits.length at h
  rw [Nat.mul_comm (i.d*i.d),← Nat.mul_assoc]
  omega

theorem square (i : Case) : i.d*i.d ≤ i.bits.length :=
  (square_tenth i).trans (Nat.div_le_self _ _)

theorem length_credit_tenth (i : Case) :
    i.credit ≤ 2^((i.bits.length / 10) * Nat.sqrt (i.bits.length / 10))*(i.bits.length+1) := by
  apply Nat.mul_le_mul_right (i.bits.length+1)
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (square_tenth i) (Nat.le_sqrt.mpr (square_tenth i))

theorem length_credit (i : Case) :
    i.credit ≤ 2^(i.bits.length * Nat.sqrt i.bits.length)*(i.bits.length+1) := by
  apply Nat.mul_le_mul_right (i.bits.length+1)
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (square i) (Nat.le_sqrt.mpr (square i))

#print axioms length_floor
#print axioms square_tenth
#print axioms square
#print axioms length_credit_tenth
#print axioms length_credit
end FastLaw.TM.Case
