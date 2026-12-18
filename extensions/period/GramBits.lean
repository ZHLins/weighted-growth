import MinorHeight

namespace FastLaw

open WG.Height
variable {k d s a m : ℕ}

/-- First evaluate a word over the rationals, then clear the reduced entries
of the resulting matrix with one positive common denominator. -/
def reword (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (w : List (Fin a)) :=
  numerator (w.map A).prod

/-- The adjusted parameter allows reuse of the word and Gram bounds after
a fresh denominator has been formed from all reduced entries. -/
def rewordSize (d s : ℕ) := s*(d*d+1)+d+1

theorem reword_height (A : Fin a → Matrix (Fin d) (Fin d) ℚ)
    (h : ∀ i, InputBits (A i) s) (w : List (Fin a)) (len : w.length ≤ N d+1) (i j : Fin d) :
    (reword A w i j).natAbs ≤ 2^wordBits d (rewordSize d s) := by
  obtain ⟨q,Z,hZ⟩ := wordCoarse A h w
  have u := clearInput _ (reduced hZ)
  apply (u.2.2 i j).1.trans
  apply Nat.pow_le_pow_right (by decide)
  have le : w.length * (s*(d*d+1)+d)+1 ≤ (N d+1)*rewordSize d s := by
    unfold rewordSize
    rw [Nat.mul_add (N d+1), Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ len) (Nat.succ_pos _)
  unfold wordBits
  apply (Nat.mul_le_mul_right (d*d+1) le).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem reword_size_le (d s : ℕ) (hd : 0 < d) :
    rewordSize d s + 1 ≤ 2^(2*d^3)*(s+1) := by
  have d3 : d ≤ d^3 := Nat.le_self_pow (by decide) d
  have b : (d+1)^2 ≤ (2:ℕ)^(2*d^3) := by
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n := d)).trans_le
      (Nat.pow_le_pow_right (by decide) d3)) _
  have b₁ : d*d+1 ≤ 2^(2*d^3) := le_trans (by nlinarith) b
  have b₂ : d+2 ≤ 2^(2*d^3) := le_trans (by nlinarith) b
  unfold rewordSize
  rw [mul_add _ s 1, mul_one, mul_comm _ s]
  have := Nat.mul_le_mul_left s b₁
  omega

theorem reword_gram_width (d s : ℕ) (hd : 0 < d) :
    (N d+1)*(gramBits d (rewordSize d s)+7*d^3) ≤ 2^(33*d^3)*(s+1) := by
  apply (gram_width d (rewordSize d s) hd).trans
  apply (Nat.mul_le_mul_left _ (reword_size_le d s hd)).trans
  rw [← mul_assoc, ← pow_add, ← add_mul]

/-- The row and column words may differ. In particular the bound applies
to every bordered minor encountered by fraction-free elimination. -/
theorem reword_gram_minor_height (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d)
    (h : ∀ i, InputBits (A i) s) (hk : k ≤ N d + 1) (hm : m ≤ L d)
    (u v : Fin k → List (Fin a))
    (hu : ∀ i, (u i).length ≤ N d+1) (hv : ∀ i, (v i).length ≤ N d+1) :
    (Matrix.of (fun i j => gramEntry (reword A (u i)) (reword A (v j)) m)).det.natAbs
      ≤ 2^(2^(33*d^3)*(s+1)) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (reword_gram_width d s hd))
  apply minor_height _ _ hd hk
  intro i j
  exact gram_entry_height hm (reword_height A h _ (hu i)) (reword_height A h _ (hv j))

/-- Magnitude before exact division when the four operands obey the preceding
minor bound. The estimate incorporates the cost of forming a new denominator. -/
theorem reword_bareiss_numerator_height (d s : ℕ) (hd : 0 < d) {p q x y : ℤ}
    (hp : p.natAbs ≤ 2^(2^(33*d^3)*(s+1)))
    (hq : q.natAbs ≤ 2^(2^(33*d^3)*(s+1)))
    (hx : x.natAbs ≤ 2^(2^(33*d^3)*(s+1)))
    (hy : y.natAbs ≤ 2^(2^(33*d^3)*(s+1))) :
    (p*q-x*y).natAbs ≤ 2^(2^(35*d^3)*(s+1)) := by
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul hp hq) (Nat.mul_le_mul hx hy)).trans
  rw [← pow_add,← two_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have pos := pow_pos hd 3
  have b : 0 < 2^(33*d^3)*(s+1) := by positivity
  calc
    _ ≤ 2^2 * (2^(33*d^3)*(s+1)) := by omega
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms reword_height
#print axioms reword_size_le
#print axioms reword_gram_width
#print axioms reword_gram_minor_height
#print axioms reword_bareiss_numerator_height
end FastLaw
