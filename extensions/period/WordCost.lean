import BiDegree
import MinorHeight
import HomSpace

namespace FastLaw
open WG.Height
open Hom (Mat)

variable {d a s : ℕ}

def integerValue (w : List Bool) (X Y : Mat ℤ d) : Mat ℤ d :=
  (w.map (fun b => if b then Y else X)).prod

/-- The denominator of a substituted word depends only on its bidegree. -/
theorem integerValue_cleared {b p q : ℕ} {x y : Mat ℚ d} {X Y : Mat ℤ d}
    (hx : Cleared x p X b) (hy : Cleared y q Y b) (w : List Bool) :
    Cleared (wordValue w x y) (p ^ w.count false * q ^ w.count true)
      (integerValue w X Y) (w.length * (b + d)) := by
  induction w with
  | nil => simpa [wordValue, integerValue] using (WG.Height.identity (d := d))
  | cons c w ih =>
    have le : d ≤ 2^d := Nat.lt_two_pow_self.le
    have len : (w.length + 1) * (b + d) = b + w.length * (b + d) + d := by ring
    cases c
    · have eq : p ^ (w.count false + 1) * q ^ w.count true =
          p * (p ^ w.count false * q ^ w.count true) := by ring
      simpa [wordValue, integerValue, len, eq] using WG.Height.multiply hx ih le
    · have eq : p ^ w.count false * q ^ (w.count true + 1) =
          q * (p ^ w.count false * q ^ w.count true) := by ring
      simpa [wordValue, integerValue, len, eq] using WG.Height.multiply hy ih le

theorem cleared_compare {p b c : ℕ} {x y : Mat ℚ d} {X Y : Mat ℤ d}
    (hx : Cleared x p X b) (hy : Cleared y p Y c) :
    X = Y ↔ x = y := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.1.ne'
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [← Rat.intCast_inj, ← (hx.2.2 i j).2, ← (hy.2.2 i j).2, mul_right_inj' hp]

variable (A : Fin a → Mat ℚ d)

def integerPairTest (u v : List (Fin a)) : Bool :=
  let X := integerWord A u
  let Y := integerWord A v
  decide (integerValue (pair d).1 X Y = integerValue (pair d).2 X Y)

/-- Compare the two integer products directly. No normalization after
the last matrix multiplication is needed. -/
theorem integerPairTest_iff (hd : 0 < d) (h : ∀ i, InputBits (A i) s)
    (u v : List (Fin a)) :
    integerPairTest A u v = true ↔
    wordValue (pair d).1 (u.map A).prod (v.map A).prod =
    wordValue (pair d).2 (u.map A).prod (v.map A).prod := by
  have hu := wordOfBits A h u
  have hv := wordOfBits A h v
  have left := integerValue_cleared (weaken hu (le_max_left _ _))
    (weaken hv (le_max_right _ _)) (pair d).1
  have right := integerValue_cleared (weaken hu (le_max_left _ _))
    (weaken hv (le_max_right _ _)) (pair d).2
  obtain ⟨l₀,l₁,r₀,r₁,_⟩ := pair_bidegree d hd
  rw [l₀, l₁] at left
  rw [r₀, r₁] at right
  rw [integerPairTest, decide_eq_true_eq]
  exact cleared_compare left right

def evalHeight (d s : ℕ) := L d * (wordBits d s + d)

theorem eval_width (d s : ℕ) (hd : 0 < d) :
    2 * evalHeight d s + d + 2 ≤ 2^(24*d^3) * (s+1) := by
  have f : WG.Bit.factor d (L d) ≤ 2^(21*d^3) :=
    (Nat.le_succ _).trans (factor_upper d hd)
  have g : 2 * evalHeight d s ≤ 2^(23*d^3) * (s+1) := by
    rw [show 2 * evalHeight d s = gramBits d s by unfold evalHeight gramBits; ring]
    apply (gram_factor d s).trans
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left 4 f).trans
    rw [show (4:ℕ) = 2^2 from rfl, ← pow_add]
    have := pow_pos hd 3
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dc : d ≤ d^3 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)
  have extra : d+2 ≤ 2^(23*d^3) * (s+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos s))
    apply (Nat.lt_two_pow_self (n := d+1)).trans_le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 * (2^(23*d^3) * (s+1)) := by omega
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem eval_word_height (h : ∀ i, InputBits (A i) s)
    (u : List (Fin a)) (hu : u.length ≤ N d + 1) (i j : Fin d) :
    (integerWord A u i j).natAbs ≤ 2^evalHeight d s := by
  apply (integer_word_height A h u hu i j).trans
  have pos : 0 < L d := lt_of_lt_of_le (by positivity) (L_lower d)
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ d).trans (Nat.le_mul_of_pos_left _ pos))

theorem eval_value_height (h : ∀ i, InputBits (A i) s)
    (u v : List (Fin a)) (hu : u.length ≤ N d + 1) (hv : v.length ≤ N d + 1)
    (w : List Bool) (hw : w.length ≤ L d) (i j : Fin d) :
    (integerValue w (integerWord A u) (integerWord A v) i j).natAbs ≤
    2^evalHeight d s := by
  have rep (p : List (Fin a)) (hp : p.length ≤ N d + 1) :
      Cleared (p.map A).prod (p.map (denominator ∘ A)).prod (integerWord A p) (wordBits d s) :=
    weaken (WG.Height.word A (denominator ∘ A) (numerator ∘ A)
      (fun t => clearInput (A t) (h t)) Nat.lt_two_pow_self.le p)
      (Nat.mul_le_mul_right _ hp)
  have value := integerValue_cleared (rep u hu) (rep v hv) w
  exact (value.2.2 i j).1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hw))

/-- Any subset of a dot product, including a singleton or a partial sum in
any order. The extra bit is for a sign. -/
theorem eval_dot_width (hd : 0 < d) {X Y : Mat ℤ d}
    (hx : ∀ i j, (X i j).natAbs ≤ 2^evalHeight d s)
    (hy : ∀ i j, (Y i j).natAbs ≤ 2^evalHeight d s)
    (i j : Fin d) (t : Finset (Fin d)) :
    (∑ k ∈ t, X i k * Y k j).natAbs.size + 1 ≤ 2^(24*d^3) * (s+1) := by
  have mag : (∑ k ∈ t, X i k * Y k j).natAbs ≤ 2^(2*evalHeight d s + d) := by
    apply (Int.natAbs_sum_le _ _).trans
    have sum : (∑ k ∈ t, (X i k * Y k j).natAbs) ≤
        t.card • ((2:ℕ)^evalHeight d s * 2^evalHeight d s) := by
      apply Finset.sum_le_card_nsmul
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hx _ _) (hy _ _)
    have size : t.card ≤ d := by simpa using Finset.card_le_univ t
    rw [nsmul_eq_mul, Nat.cast_id, ← pow_add] at sum
    rw [two_mul, pow_add, Nat.mul_comm]
    exact sum.trans (Nat.mul_le_mul_right _ (size.trans Nat.lt_two_pow_self.le))
  exact (Nat.add_le_add_right (magnitudeBits mag) 1).trans (eval_width d s hd)

/-- An overapproximation of all matrices encountered in the two stages.
It allows arbitrary subwords, hence every prefix for either association. -/
def evalRange (u v : List (Fin a)) (X : Mat ℤ d) : Prop :=
  (∃ w : List (Fin a), w.length ≤ N d + 1 ∧ X = integerWord A w) ∨
  (∃ p : List Bool, p.length ≤ L d ∧
    X = integerValue p (integerWord A u) (integerWord A v))

def evalSafe (u v : List (Fin a)) (width : ℕ) : Prop :=
  (∀ X, evalRange A u v X → ∀ i j, (X i j).natAbs.size + 1 ≤ width) ∧
  (∀ X Y, evalRange A u v X → evalRange A u v Y → ∀ i j (t : Finset (Fin d)),
    (∑ k ∈ t, X i k * Y k j).natAbs.size + 1 ≤ width)

theorem eval_safe (hd : 0 < d) (h : ∀ i, InputBits (A i) s)
    (u v : List (Fin a)) (hu : u.length ≤ N d + 1) (hv : v.length ≤ N d + 1) :
    evalSafe A u v (2^(24*d^3)*(s+1)) := by
  have hX : ∀ X, evalRange A u v X → ∀ i j, (X i j).natAbs ≤ 2^evalHeight d s := by
    rintro X (⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact eval_word_height A h w hw
    · exact eval_value_height A h u v hu hv p hp
  constructor
  · intro X hx i j
    have le := magnitudeBits (hX X hx i j)
    have cap := eval_width d s hd
    omega
  · intro X Y hx hy
    exact eval_dot_width hd (hX _ hx) (hX _ hy)

/-- The actual two law products are covered by the width estimate. -/
theorem pair_in_range (u v : List (Fin a)) :
    evalRange A u v (integerValue (pair d).1 (integerWord A u) (integerWord A v)) ∧
    evalRange A u v (integerValue (pair d).2 (integerWord A u) (integerWord A v)) := by
  obtain ⟨_, _, _, l, r⟩ := pair_spec d
  exact ⟨Or.inr ⟨_, l.le, rfl⟩, Or.inr ⟨_, r.le, rfl⟩⟩

/-- The initial clearing step has the same width bound, including all
partial denominator products, exact quotients, and signed numerators. -/
theorem input_clear_width (hd : 0 < d) (h : ∀ i, InputBits (A i) s) (i : Fin a) :
    let X := A i
    let b := 2^(24*d^3)*(s+1)
    (∀ t : Finset (Fin d × Fin d), (∏ p ∈ t, (X p.1 p.2).den).size + 1 ≤ b) ∧
    (∀ r c, (denominator X / (X r c).den).size + 1 ≤ b ∧
      (numerator X r c).natAbs.size + 1 ≤ b) := by
  intro X b
  have le : s*(d*d+1) ≤ evalHeight d s := by
    have pos : 0 < L d := lt_of_lt_of_le (by positivity) (L_lower d)
    apply le_trans _ (Nat.le_mul_of_pos_left (wordBits d s + d) pos)
    apply le_trans _ (Nat.le_add_right _ d)
    exact (Nat.le_add_right _ d).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (N d)))
  have width : ∀ n : ℕ, n ≤ 2^(s*(d*d+1)) → n.size + 1 ≤ b := by
    intro n hn
    have len := magnitudeBits hn
    have cap := eval_width d s hd
    unfold b
    omega
  have clear := clearInput X (h i)
  constructor
  · intro t
    apply width
    have card : t.card ≤ d*d := by simpa using Finset.card_le_univ t
    have cmp : (∏ p ∈ t, (X p.1 p.2).den) ≤ ∏ _ ∈ t, (2:ℕ)^s :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun p _ => (Nat.size_le.mp (h i p.1 p.2).2).le)
    rw [Finset.prod_const, ← pow_mul] at cmp
    exact cmp.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (card.trans (Nat.le_succ _))))
  · intro r c
    exact ⟨width _ ((Nat.div_le_self _ _).trans clear.2.1), width _ (clear.2.2 r c).1⟩

theorem short_integer_test (hd : 0 < d) (h : ∀ i, InputBits (A i) s)
    {x y : Mat ℚ d} (hx : x ∈ Hom.short A (N d + 1)) (hy : y ∈ Hom.short A (N d + 1)) :
    ∃ u v : List (Fin a), u ≠ [] ∧ v ≠ [] ∧ u.length ≤ N d + 1 ∧ v.length ≤ N d + 1 ∧
      (u.map A).prod = x ∧ (v.map A).prod = y ∧
      (integerPairTest A u v = true ↔ wordValue (pair d).1 x y = wordValue (pair d).2 x y) ∧
      evalSafe A u v (2^(24*d^3)*(s+1)) := by
  obtain ⟨u, nu, hu, rfl⟩ := hx
  obtain ⟨v, nv, hv, rfl⟩ := hy
  exact ⟨u, v, nu, nv, hu, hv, rfl, rfl, integerPairTest_iff A hd h u v,
    eval_safe A hd h u v hu hv⟩

theorem basis_integer_test (hd : 0 < d) (h : ∀ i, InputBits (A i) s)
    {x y : Mat ℚ d} (hx : x ∈ Hom.short A (N d)) (hy : y ∈ Hom.short A (N d)) :
    ∃ u v : List (Fin a), u ≠ [] ∧ v ≠ [] ∧ u.length ≤ N d ∧ v.length ≤ N d ∧
      (u.map A).prod = x ∧ (v.map A).prod = y ∧
      (integerPairTest A u v = true ↔ wordValue (pair d).1 x y = wordValue (pair d).2 x y) ∧
      evalSafe A u v (2^(24*d^3)*(s+1)) := by
  obtain ⟨u, nu, hu, rfl⟩ := hx
  obtain ⟨v, nv, hv, rfl⟩ := hy
  exact ⟨u, v, nu, nv, hu, hv, rfl, rfl, integerPairTest_iff A hd h u v,
    eval_safe A hd h u v (hu.trans (Nat.le_succ _)) (hv.trans (Nat.le_succ _))⟩

#print axioms integerValue_cleared
#print axioms cleared_compare
#print axioms integerPairTest_iff
#print axioms eval_width
#print axioms eval_word_height
#print axioms eval_value_height
#print axioms eval_dot_width
#print axioms eval_safe
#print axioms pair_in_range
#print axioms input_clear_width
#print axioms short_integer_test
#print axioms basis_integer_test
end FastLaw
