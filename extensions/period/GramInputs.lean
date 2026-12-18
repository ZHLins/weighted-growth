import GramBits
import HomSpace

namespace FastLaw

open WG.Height
variable {d a m s : ℕ}

theorem gram_reword_bits (d s : ℕ) (hd : 0 < d) :
    gramBits d (rewordSize d s) ≤ 2^(33*d^3)*(s+1) :=
  (Nat.le_add_right _ (7*d^3)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (N d))).trans (reword_gram_width d s hd))

variable (A : Fin a → Hom.Mat ℚ d)

/-- Bound every power of every partial dot product. A prefix of any ordering
of the slots is allowed, so cancellation in the full sum is unnecessary. -/
theorem gram_partial_power (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (X Y : Hom.Mat ℚ d) (hx : X ∈ Hom.short A (N d+1)) (hy : Y ∈ Hom.short A (N d+1))
    (T : Finset (Hom.Slot d)) (j : ℕ) (hj : j ≤ L d) :
    ((∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2)^j).natAbs
      ≤ 2^(2^(33*d^3)*(s+1)) := by
  let b := wordBits d (rewordSize d s)
  have coord (Z : Hom.Mat ℚ d) (hz : Z ∈ Hom.short A (N d+1)) (i k : Fin d) :
      (numerator Z i k).natAbs ≤ 2^b := by
    obtain ⟨w,_,len,rfl⟩ := hz
    exact reword_height A hb w len i k
  have acc : (∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2).natAbs ≤
      2^(2*b+2*d) := by
    apply (Int.natAbs_sum_le _ _).trans
    have bd : (∑ t ∈ T, (numerator X t.1 t.2 * numerator Y t.1 t.2).natAbs)
        ≤ T.card • (2^b * 2^b : ℕ) := by
      apply Finset.sum_le_card_nsmul
      intro t _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (coord X hx _ _) (coord Y hy _ _)
    have count : T.card ≤ d*d := by
      simpa only [Hom.Slot, Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ T
    rw [nsmul_eq_mul,Nat.cast_id] at bd
    rw [two_mul,two_mul,add_comm (b+b),pow_add,pow_add,pow_add]
    exact bd.trans (Nat.mul_le_mul_right _ (count.trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)))
  rw [Int.natAbs_pow]
  apply (Nat.pow_le_pow_left acc j).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hj).trans
    (gram_reword_bits d s hd))

/-- Joint estimate for the products, partial accumulators and intermediate
powers used to fill one entry of the initial integer Gram matrix. -/
theorem gram_input_bounds (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hm : m ≤ L d) (X Y : Hom.Mat ℚ d)
    (hx : X ∈ Hom.short A (N d+1)) (hy : Y ∈ Hom.short A (N d+1)) :
    let B := 2^(2^(33*d^3)*(s+1))
    (∀ t : Hom.Slot d, (numerator X t.1 t.2 * numerator Y t.1 t.2).natAbs ≤ B) ∧
    (∀ T : Finset (Hom.Slot d),
      (∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2).natAbs ≤ B) ∧
    (∀ j ≤ m, (gramEntry (numerator X) (numerator Y) j).natAbs ≤ B) := by
  intro B
  have one : 1 ≤ L d := (Nat.one_le_two_pow).trans (L_lower d)
  have acc (T : Finset (Hom.Slot d)) :
      (∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2).natAbs ≤ B := by
    simpa only [pow_one] using gram_partial_power A hd hb X Y hx hy T 1 one
  exact ⟨fun t => by simpa only [Finset.sum_singleton] using acc {t}, acc,
    fun j hj => gram_partial_power A hd hb X Y hx hy Finset.univ j (hj.trans hm)⟩

#print axioms gram_reword_bits
#print axioms gram_partial_power
#print axioms gram_input_bounds

end FastLaw
