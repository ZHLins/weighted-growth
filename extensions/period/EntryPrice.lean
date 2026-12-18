import GramBits
import HomSpace

namespace FastLaw

open WG.Height
variable {a d s : ℕ}

/-- Signed storage widths for reduced data and for unreduced cross products. -/
def queueBits (d s : ℕ) := 2^(33*d^3)*(s+1)
def temporaryBits (d s : ℕ) := 2^(35*d^3)*(s+1)

def RatBudget (b : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs.size + 1 ≤ b ∧ x.den.size + 1 ≤ b

/-- The direct fraction formulas for multiplication and addition. -/
def TempBudget (b : ℕ) (x y : ℚ) : Prop :=
  (x.num*y.num).natAbs.size + 1 ≤ b ∧ (x.den*y.den).size + 1 ≤ b ∧
  (x.num*y.den).natAbs.size + 1 ≤ b ∧ (y.num*x.den).natAbs.size + 1 ≤ b ∧
  (x.num*y.den + y.num*x.den).natAbs.size + 1 ≤ b

theorem queue_width (d s : ℕ) (hd : 0 < d) :
    2*wordBits d (rewordSize d s)+d+2 ≤ queueBits d s := by
  let b := wordBits d (rewordSize d s)
  have two : 2 ≤ L d :=
    (show 2 ≤ 2^(4*d) from Nat.one_lt_two_pow (by omega)).trans (L_lower d)
  have g : gramBits d (rewordSize d s) ≤ queueBits d s :=
    (Nat.le_add_right _ (7*d^3)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (N d))).trans (reword_gram_width d s hd))
  exact le_trans (by change 2*b+d+2 ≤ (2*b+2*d)*2; omega)
    ((Nat.mul_le_mul_left (2*b+2*d) two).trans g)

theorem temporary_width (d s : ℕ) (hd : 0 < d) :
    2*queueBits d s + 3 ≤ temporaryBits d s := by
  have pos := pow_pos hd 3
  have cap := queue_width d s hd
  calc
    _ ≤ 2^2 * queueBits d s := by omega
    _ ≤ _ := by
      unfold queueBits temporaryBits
      rw [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Applies both to a product of two entries and to addition of the accumulated
dot product to the next reduced term. All quantities here precede reduction. -/
theorem rational_temporaries (hd : 0 < d) {x y : ℚ}
    (hx : RatBudget (queueBits d s) x) (hy : RatBudget (queueBits d s) y) :
    TempBudget (temporaryBits d s) x y := by
  let b := queueBits d s
  have w : ∀ n : ℕ, n ≤ 2^b * 2^b + 2^b * 2^b → n.size + 1 ≤ temporaryBits d s := by
    intro n hn
    rw [← pow_add,← two_mul,← pow_succ'] at hn
    have p := magnitudeBits hn
    have cap : 2*b+3 ≤ temporaryBits d s := temporary_width d s hd
    omega
  have half (n : ℕ) (hn : n ≤ 2^b * 2^b) : n.size + 1 ≤ temporaryBits d s :=
    w n (hn.trans (Nat.le_add_right _ _))
  have x₁ : x.num.natAbs ≤ 2^b := (Nat.size_le.mp (Nat.le_of_succ_le hx.1)).le
  have x₂ : x.den ≤ 2^b := (Nat.size_le.mp (Nat.le_of_succ_le hx.2)).le
  have y₁ : y.num.natAbs ≤ 2^b := (Nat.size_le.mp (Nat.le_of_succ_le hy.1)).le
  have y₂ : y.den ≤ 2^b := (Nat.size_le.mp (Nat.le_of_succ_le hy.2)).le
  have l : (x.num*y.den).natAbs ≤ 2^b * 2^b := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul x₁ y₂
  have r : (y.num*x.den).natAbs ≤ 2^b * 2^b := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul y₁ x₂
  refine ⟨half _ ?_, half _ (Nat.mul_le_mul x₂ y₂), half _ l, half _ r,
    w _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add l r))⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul x₁ y₁

variable (A : Fin a → Hom.Mat ℚ d)

theorem short_entry_cleared (hb : ∀ i, InputBits (A i) s)
    (X : Hom.Mat ℚ d) (hx : X ∈ Hom.short A (N d+1)) :
    Cleared X (denominator X) (numerator X) (wordBits d (rewordSize d s)) := by
  obtain ⟨w,_,len,rfl⟩ := hx
  obtain ⟨_,_,hZ⟩ := wordCoarse A hb w
  apply weaken (clearInput _ (reduced hZ))
  have le : w.length * (s*(d*d+1)+d)+1 ≤ (N d+1)*rewordSize d s := by
    unfold rewordSize
    rw [Nat.mul_add (N d+1), Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ len) (Nat.succ_pos _)
  unfold wordBits
  apply (Nat.mul_le_mul_right (d*d+1) le).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Every reduced operand, the product of any subset of the denominators,
the exact quotient and the cleared numerator satisfy a common signed width. -/
theorem short_entry_price (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (X : Hom.Mat ℚ d) (hx : X ∈ Hom.short A (N d+1)) :
    let b := queueBits d s
    InputBits X b ∧ (∀ i j, RatBudget b (X i j)) ∧
    (denominator X).size + 1 ≤ b ∧
    (∀ T : Finset (Hom.Slot d), (∏ t ∈ T, (X t.1 t.2).den).size + 1 ≤ b) ∧
    (∀ i j, (denominator X / (X i j).den).size + 1 ≤ b ∧
      (numerator X i j).natAbs.size + 1 ≤ b) := by
  intro b
  have c := short_entry_cleared A hb X hx
  have cap := queue_width d s hd
  have bits (n : ℕ) (hn : n ≤ 2^wordBits d (rewordSize d s)) : n.size + 1 ≤ b := by
    have := magnitudeBits hn
    unfold b
    omega
  have input (i j : Fin d) : RatBudget b (X i j) := by
    obtain ⟨u,v⟩ := reduced c i j
    unfold RatBudget b
    constructor <;> omega
  refine ⟨fun i j => ⟨Nat.le_of_succ_le (input i j).1, Nat.le_of_succ_le (input i j).2⟩,
    input, bits _ c.2.1, ?_, fun i j =>
    ⟨bits _ ((Nat.div_le_self _ _).trans c.2.1), bits _ (c.2.2 i j).1⟩⟩
  intro T
  apply bits
  apply le_trans _ c.2.1
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ => Rat.den_pos _)

def dotSum (X Y : Hom.Mat ℚ d) (i j : Fin d) (T : Finset (Fin d)) : ℚ :=
  ∑ k ∈ T, X i k * Y k j

/-- The same denominator works for the products and for every partial sum.
This controls reduced rational arithmetic without assuming that the algorithm
carries a common denominator in its state. -/
theorem dot_price (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (X Y : Hom.Mat ℚ d) (hx : X ∈ Hom.short A (N d+1)) (hy : Y ∈ Hom.short A (N d+1))
    (i j : Fin d) (T : Finset (Fin d)) :
    RatBudget (queueBits d s) (dotSum X Y i j T) := by
  let b := wordBits d (rewordSize d s)
  have x := short_entry_cleared A hb X hx
  have y := short_entry_cleared A hb Y hy
  let z : ℤ := ∑ k ∈ T, numerator X i k * numerator Y k j
  have mag : z.natAbs ≤ 2^(2*b+d) := by
    apply (Int.natAbs_sum_le _ _).trans
    have sum : (∑ k ∈ T, (numerator X i k * numerator Y k j).natAbs) ≤
        T.card • (2^b * 2^b : ℕ) := by
      apply Finset.sum_le_card_nsmul
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (x.2.2 i k).1 (y.2.2 k j).1
    have size : T.card ≤ d := by simpa using Finset.card_le_univ T
    rw [nsmul_eq_mul, Nat.cast_id, ← pow_add] at sum
    rw [two_mul, pow_add, Nat.mul_comm]
    exact sum.trans (Nat.mul_le_mul_right _ (size.trans Nat.lt_two_pow_self.le))
  have den : denominator X * denominator Y ≤ 2^(2*b+d) := by
    rw [two_mul]
    apply (Nat.mul_le_mul x.2.1 y.2.1).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have eq : ((denominator X * denominator Y : ℕ) : ℚ) * dotSum X Y i j T = (z : ℚ) := by
    unfold dotSum z
    rw [Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_mul, ← (x.2.2 i k).2, ← (y.2.2 k j).2]
    exact mul_mul_mul_comm _ _ _ _
  obtain ⟨p,q⟩ := reducedEntry (Nat.mul_pos x.1 y.1) eq
  have cap : 2*b+d+2 ≤ queueBits d s := queue_width d s hd
  exact ⟨(Nat.add_le_add_right (magnitudeBits (p.trans mag)) 1).trans cap,
    (Nat.add_le_add_right (magnitudeBits (q.trans den)) 1).trans cap⟩

/-- Joint coverage of the full product, individual terms, partial sums and
both kinds of temporary fractions when the queue is extended. -/
theorem entry_price (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (X Y : Hom.Mat ℚ d) (hx : X ∈ Hom.short A (N d+1)) (hy : Y ∈ Hom.short A (N d+1)) :
    let b := queueBits d s
    let t := temporaryBits d s
    InputBits (X*Y) b ∧
    (∀ i j, RatBudget b ((X*Y) i j)) ∧
    (∀ i j k, RatBudget b (X i k * Y k j)) ∧
    (∀ i j T, RatBudget b (dotSum X Y i j T)) ∧
    (∀ i j k, TempBudget t (X i k) (Y k j)) ∧
    (∀ i j k T, TempBudget t (dotSum X Y i j T) (X i k * Y k j)) := by
  intro b t
  have h := dot_price A hd hb X Y hx hy
  have full (i j : Fin d) : RatBudget b ((X*Y) i j) := by
    rw [Matrix.mul_apply]
    exact h i j Finset.univ
  have term (i j k : Fin d) : RatBudget b (X i k * Y k j) := by
    simpa only [dotSum,Finset.sum_singleton] using h i j {k}
  have x := (short_entry_price A hd hb X hx).2.1
  have y := (short_entry_price A hd hb Y hy).2.1
  exact ⟨fun i j => ⟨Nat.le_of_succ_le (full i j).1, Nat.le_of_succ_le (full i j).2⟩,
    full, term, h,
    fun i j k => rational_temporaries hd (x i k) (y k j),
    fun i j k T => rational_temporaries hd (h i j T) (term i j k)⟩

theorem input_short (i : Fin a) : A i ∈ Hom.short A (N d+1) :=
  ⟨[i], by simp, by simp, by simp⟩

#print axioms queue_width
#print axioms temporary_width
#print axioms rational_temporaries
#print axioms short_entry_cleared
#print axioms short_entry_price
#print axioms dot_price
#print axioms entry_price
#print axioms input_short

end FastLaw
