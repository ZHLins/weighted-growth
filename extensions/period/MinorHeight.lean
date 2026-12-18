import HeightFloor

namespace FastLaw
open WG.Height
variable {k d s a m : ℕ}

/-- Elementary magnitude bound for an integral matrix of any order, including zero. -/
theorem det_magnitude (A : Matrix (Fin k) (Fin k) ℤ) (b : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ 2^b) :
    A.det.natAbs ≤ k.factorial * (2^b)^k := by
  rw [Matrix.det_apply]
  apply le_trans (Int.natAbs_sum_le _ _)
  have point (σ : Equiv.Perm (Fin k)) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs ≤ (2^b)^k := by
    rw [Units.smul_def,smul_eq_mul,Int.natAbs_mul,Int.units_natAbs,one_mul,Int.natAbs_prod]
    have le : (∏ i, (A (σ i) i).natAbs) ≤ ∏ _ : Fin k, 2^b :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => h _ _)
    simpa using le
  have sum : (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs) ≤
      (Finset.univ : Finset (Equiv.Perm (Fin k))).card • ((2^b)^k) := by
    apply Finset.sum_le_card_nsmul
    exact fun σ _ => point σ
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at sum
  exact sum

theorem N_succ_height (d : ℕ) (hd : 0 < d) : N d + 1 ≤ 2^(7*d^3) := by
  apply Nat.succ_le_of_lt
  have pos := pow_pos hd 3
  exact lt_of_le_of_lt (N_tight d hd) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem minor_height (d b : ℕ) (hd : 0 < d) (hk : k ≤ N d + 1)
    (A : Matrix (Fin k) (Fin k) ℤ) (h : ∀ i j, (A i j).natAbs ≤ 2^b) :
    A.det.natAbs ≤ 2^((N d+1)*(b+7*d^3)) := by
  apply (det_magnitude A b h).trans
  have f := (Nat.factorial_le_pow k).trans
    (Nat.pow_le_pow_left (hk.trans (N_succ_height d hd)) k)
  apply (Nat.mul_le_mul_right _ f).trans
  rw [← mul_pow,← pow_add,← pow_mul,add_comm (7*d^3),mul_comm (b+7*d^3)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk)

def wordBits (d s : ℕ) := (N d+1)*(s*(d*d+1)+d)
def gramBits (d s : ℕ) := (2*wordBits d s+2*d)*L d

def gramEntry (X Y : Matrix (Fin d) (Fin d) ℤ) (m : ℕ) : ℤ :=
  (∑ i : Fin d × Fin d, X i.1 i.2 * Y i.1 i.2)^m

theorem gram_entry_height {X Y : Matrix (Fin d) (Fin d) ℤ} (hm : m ≤ L d)
    (hx : ∀ i j, (X i j).natAbs ≤ 2^wordBits d s)
    (hy : ∀ i j, (Y i j).natAbs ≤ 2^wordBits d s) :
    (gramEntry X Y m).natAbs ≤ 2^gramBits d s := by
  have sum : (∑ i : Fin d × Fin d, X i.1 i.2 * Y i.1 i.2).natAbs ≤
      2^(2*wordBits d s+2*d) := by
    apply le_trans (Int.natAbs_sum_le _ _)
    have bd : (∑ i : Fin d × Fin d, (X i.1 i.2 * Y i.1 i.2).natAbs) ≤
        (Finset.univ : Finset (Fin d × Fin d)).card • (2^wordBits d s * 2^wordBits d s) := by
      apply Finset.sum_le_card_nsmul
      intro i _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hx _ _) (hy _ _)
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at bd
    rw [two_mul,two_mul,add_comm (wordBits d s + wordBits d s),pow_add,pow_add,pow_add]
    exact bd.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le))
  rw [gramEntry,Int.natAbs_pow,gramBits,pow_mul]
  exact (Nat.pow_le_pow_left sum m).trans (Nat.pow_le_pow_right (by positivity) hm)

theorem gram_factor (d s : ℕ) :
    gramBits d s ≤ 4 * WG.Bit.factor d (L d) * (s+1) := by
  let q := (N d + 1) * (d*d+1+d) + 1
  have w : wordBits d s ≤ q * (s+1) := by
    unfold wordBits
    apply le_trans _ (Nat.mul_le_mul_right (s+1) (Nat.le_succ ((N d + 1) * (d*d+1+d))))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have le : d ≤ q * (s+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_right q (by omega))
    have t := Nat.le_mul_of_pos_left (d*d+1+d) (by omega : 0 < N d+1)
    unfold q
    omega
  change (2*wordBits d s+2*d)*L d ≤ 4 * (L d*q) * (s+1)
  calc
    _ ≤ 4 * (q*(s+1)) * L d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem gram_width (d s : ℕ) (hd : 0 < d) :
    (N d+1)*(gramBits d s+7*d^3) ≤ 2^(31*d^3)*(s+1) := by
  have pos := pow_pos hd 3
  have h : WG.Bit.factor d (L d) ≤ 2^(21*d^3) :=
    le_trans (Nat.le_succ _) (factor_upper d hd)
  have g := (gram_factor d s).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h))
  rw [mul_assoc] at g
  have e : 7*d^3 ≤ 2^(21*d^3)*(s+1) :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  calc
    _ ≤ 2^(7*d^3)*(2^3*(2^(21*d^3)*(s+1))) :=
      Nat.mul_le_mul (N_succ_height d hd) (by omega)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

def integerWord (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (w : List (Fin a)) :=
  (w.map (numerator ∘ A)).prod

theorem integer_word_height (A : Fin a → Matrix (Fin d) (Fin d) ℚ)
    (h : ∀ i, InputBits (A i) s) (w : List (Fin a)) (len : w.length ≤ N d+1) (i j : Fin d) :
    (integerWord A w i j).natAbs ≤ 2^wordBits d s := by
  have u := WG.Height.word A (denominator ∘ A) (numerator ∘ A)
    (fun i => clearInput (A i) (h i)) Nat.lt_two_pow_self.le w
  exact (u.2.2 i j).1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ len))

/-- Rows and columns may use distinct words. In particular this bounds
nonprincipal bordered minors of the integral polynomial-kernel matrix. -/
theorem gram_minor_height (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d)
    (h : ∀ i, InputBits (A i) s) (hk : k ≤ N d + 1) (hm : m ≤ L d)
    (u v : Fin k → List (Fin a))
    (hu : ∀ i, (u i).length ≤ N d+1) (hv : ∀ i, (v i).length ≤ N d+1) :
    (Matrix.of (fun i j => gramEntry (integerWord A (u i)) (integerWord A (v j)) m)).det.natAbs
      ≤ 2^(2^(31*d^3)*(s+1)) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (gram_width d s hd))
  apply minor_height _ _ hd hk
  intro i j
  exact gram_entry_height hm (integer_word_height A h _ (hu i))
    (integer_word_height A h _ (hv j))

/-- The two products are subtracted before any division. This estimate
assumes the four inputs satisfy the minor bound, without assuming that
an implementation of elimination maintains that invariant. -/
theorem bareiss_numerator_height (d s : ℕ) (hd : 0 < d) {p q x y : ℤ}
    (hp : p.natAbs ≤ 2^(2^(31*d^3)*(s+1)))
    (hq : q.natAbs ≤ 2^(2^(31*d^3)*(s+1)))
    (hx : x.natAbs ≤ 2^(2^(31*d^3)*(s+1)))
    (hy : y.natAbs ≤ 2^(2^(31*d^3)*(s+1))) :
    (p*q-x*y).natAbs ≤ 2^(2^(33*d^3)*(s+1)) := by
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul hp hq) (Nat.mul_le_mul hx hy)).trans
  rw [← pow_add,← two_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have hp := pow_pos hd 3
  have pos : 0 < 2^(31*d^3)*(s+1) := by positivity
  calc
    _ ≤ 2^2 * (2^(31*d^3)*(s+1)) := by omega
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms N_succ_height
#print axioms det_magnitude
#print axioms minor_height
#print axioms gram_entry_height
#print axioms gram_factor
#print axioms gram_width
#print axioms integer_word_height
#print axioms gram_minor_height
#print axioms bareiss_numerator_height
end FastLaw
