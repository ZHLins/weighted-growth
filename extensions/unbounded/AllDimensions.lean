import ExpUpper
import LocalGrowth

namespace ShortLaw

theorem length_upper (d : ℕ) : L d ≤ 2^(4*d^3) := by
  cases d with
  | zero => simp [L]
  | succ n =>
    let d := n+1
    change (3*Q d*2^d)^d ≤ 2^(4*d^3)
    calc
      _ ≤ (2^2*2^(4*(d*(d-1)))*2^d)^d :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
          (Qupper_sharp d))) _
      _ = 2^((2+4*(d*(d-1))+d)*d) := by rw [← pow_add,← pow_add,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        unfold d
        rw [Nat.add_sub_cancel]
        ring_nf
        omega)

/-- Common binary identities in dimension d over the rationals. -/
def lengths (d : ℕ) : Set ℕ :=
  {n | ∃ u v : List Bool, u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧
    Constants.Common ℚ d u v ∧ u.length = n ∧ v.length = n}

open LawBound in
theorem shortest {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, IsLeast (lengths d) n ∧
      2 * (∑ i ∈ orders d, i.totient * depth d i) + 4 * (d-1) ≤ n ∧
      d^4 ≤ 10^20 * n * (Nat.log 2 d + 1) ∧ n ≤ L d ∧ L d ≤ 2^(4*d^3) := by
  classical
  obtain ⟨a,b,h,ha,hb⟩ := pairInfo d
  have upper : L d ∈ lengths d := ⟨_,_,a,b,h,common d (by omega),ha,hb⟩
  have he : ∃ n, n ∈ lengths d := ⟨_,upper⟩
  have best : IsLeast (lengths d) (Nat.find he) :=
    ⟨Nat.find_spec he,fun _ hx => Nat.find_min' he hx⟩
  refine ⟨_,best,?_,?_,best.2 upper,length_upper _⟩
  · obtain ⟨u,v,_,_,ne,law,eq,_⟩ := best.1
    exact (charZero_length hd law ne).1.trans_eq eq
  · obtain ⟨u,v,_,_,ne,law,eq,_⟩ := best.1
    rw [← eq]
    exact quartic_dimension hd law ne

#check shortest
#print axioms length_upper
#print axioms shortest
end ShortLaw
