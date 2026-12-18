import Unary

namespace FastLaw.TM
open WG.Tape WG.Gen
variable {ι : Type} {b n m d : ι → ℕ} {x : ι → Bits}

/-- Exact multiplication and division recurrence. No factorial needs
to be written in unary, even when the last coefficient is very small. -/
theorem choose_step (m j : ℕ) :
    ((m+j+1) * (m+j).choose j) / (j+1) = (m+(j+1)).choose (j+1) := by
  rw [Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos j),Nat.add_assoc]

theorem choose_prefix (m n j : ℕ) (h : j ≤ n) :
    (m+j).choose j ≤ (m+n).choose n := by
  rw [← Nat.choose_symm_add,← Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (Nat.add_le_add_left h _)

theorem F.choose (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i)))
    (size : Small b (fun i => (m i+n i).choose (n i))) :
    F b x (fun i => un ((m i+n i).choose (n i))) := by
  have bound := size.sub (fun j : Ix n => j.val.1)
  refine c.scan (s := fun i j => un ((m i+j).choose j))
    (by simpa using F.const c.src (un 1))
    ((bound.mono (fun j => choose_prefix _ _ _ j.property.le)).unary) ?_
  intro κ q j u _ g hj v
  have one := F.const hj.src (un 1)
  exact ((((a.weaken q g).add hj).add one).mul v).quotient (hj.add one) |>.congr
    fun i => congrArg un (choose_step _ _)

theorem F.capacity (dim : F b x (fun i => un (d i)))
    (deg : F b x (fun i => un (Hom.degree (d i)))) (hd : ∀ i, 0 < d i)
    (size : Small b (fun i => N (d i))) :
    F b x (fun i => un (Hom.capacity (d i))) := by
  have eq (i : ι) : (d i*d i-1+Hom.degree (d i)).choose (Hom.degree (d i)) =
      Hom.capacity (d i) := by
    unfold Hom.capacity Hom.bound
    have pos := Nat.mul_pos (hd i) (hd i)
    rw [show d i*d i-1+Hom.degree (d i) = d i*d i + Hom.degree (d i)-1 by omega]
  have width := (dim.mul dim).minus (F.const dim.src (un 1))
  exact (width.choose deg (size.mono fun i => (eq i).le.trans (Hom.cap_le _))).congr
    fun i => congrArg un (eq i)

#print axioms choose_step
#print axioms choose_prefix
#print axioms F.choose
#print axioms F.capacity
end FastLaw.TM
