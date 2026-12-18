import FastC

namespace FastLaw
open WG.Fixed WG.Law

private def balancedWord (w : List Bool) : Prop :=
  w.count false = 3 * w.count true

private theorem balanced_append {x y : List Bool} (hx : balancedWord x) (hy : balancedWord y) :
    balancedWord (x ++ y) := by
  unfold balancedWord at *
  rw [List.count_append, List.count_append, hx, hy, Nat.mul_add]

private theorem balanced_pow {x : List Bool} (hx : balancedWord x) (k : ℕ) :
    balancedWord (WG.Law.pow (· ++ ·) x k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact balanced_append ih hx

private theorem balanced_swaps (n : ℕ) {x y : List Bool}
    (hx : balancedWord x) (hy : balancedWord y) :
    balancedWord (swaps (· ++ ·) n x y).1 ∧ balancedWord (swaps (· ++ ·) n x y).2 := by
  induction n generalizing x y with
  | zero => exact ⟨hx, hy⟩
  | succ n ih => exact ih (balanced_append hx hy) (balanced_append hy hx)

private theorem balanced_size {w : List Bool} (h : balancedWord w) :
    4 * w.count true = w.length := by
  have sum : ∀ v : List Bool, v.count false + v.count true = v.length := by
    intro v
    induction v with
    | nil => rfl
    | cons b v ih =>
      cases b <;> simp only [List.count_cons, List.length_cons] <;> simp <;> omega
  unfold balancedWord at h
  have := sum w
  omega

/-- After the first preparation both words have the ratio 3:1. All further
operations concatenate words with that same ratio. -/
theorem pair_bidegree (d : ℕ) (hd : 0 < d) :
    (pair d).1.count false = 3 * (L d / 4) ∧
    (pair d).1.count true = L d / 4 ∧
    (pair d).2.count false = 3 * (L d / 4) ∧
    (pair d).2.count true = L d / 4 ∧
    0 < L d / 4 ∧ 0 < 3 * (L d / 4) ∧ 4 * (L d / 4) = L d := by
  have prep : balancedWord (prepare (· ++ ·) d [false] [true]).1 ∧
      balancedWord (prepare (· ++ ·) d [false] [true]).2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [prepare_next]
    exact keep_quad (m := (· ++ ·)) (P := balancedWord) balanced_append n
      (by unfold balancedWord; decide) (by unfold balancedWord; decide)
  have bal : balancedWord (pair d).1 ∧ balancedWord (pair d).2 :=
    balanced_swaps d (balanced_pow prep.1 (B d - 1)) (balanced_pow prep.2 (B d - 1))
  obtain ⟨hne, _, _, hlen, hlen'⟩ := pair_spec d
  have s := (balanced_size bal.1).trans hlen
  have t := (balanced_size bal.2).trans hlen'
  have hp := List.length_pos_iff.mpr hne
  unfold balancedWord at bal
  omega

variable {d : ℕ}

/-- Evaluate a word at the matrices assigned to false and true respectively. -/
def wordValue (w : List Bool) (x y : Mat ℚ d) : Mat ℚ d :=
  (w.map (fun b => if b then y else x)).prod

theorem word_scale (w : List Bool) (x y : Mat ℚ d) (a b : ℚ) :
    wordValue w (a • x) (b • y) =
      (a ^ w.count false * b ^ w.count true) • wordValue w x y := by
  unfold wordValue
  induction w with
  | nil => simp
  | cons c w ih =>
    cases c <;> simp [ih, smul_smul] <;> congr 1 <;> ring

/-- The same factor multiplies both sides even if a scaling factor is zero. -/
theorem pair_scale (hd : 0 < d) (x y : Mat ℚ d) (a b : ℚ) :
    let z := a ^ (3 * (L d / 4)) * b ^ (L d / 4)
    wordValue (pair d).1 (a • x) (b • y) = z • wordValue (pair d).1 x y ∧
    wordValue (pair d).2 (a • x) (b • y) = z • wordValue (pair d).2 x y := by
  obtain ⟨hx, hy, hx', hy', _⟩ := pair_bidegree d hd
  simp only [word_scale, hx, hy, hx', hy', and_self]

theorem pair_scale_iff (hd : 0 < d) (x y : Mat ℚ d) (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    wordValue (pair d).1 (a • x) (b • y) = wordValue (pair d).2 (a • x) (b • y) ↔
    wordValue (pair d).1 x y = wordValue (pair d).2 x y := by
  obtain ⟨left, right⟩ := pair_scale hd x y a b
  rw [left, right]
  exact smul_right_inj (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))

theorem pair_zero (hd : 0 < d) (x y : Mat ℚ d) (h : x = 0 ∨ y = 0) :
    wordValue (pair d).1 x y = 0 ∧ wordValue (pair d).2 x y = 0 := by
  obtain ⟨_, _, _, _, l, m, _⟩ := pair_bidegree d hd
  rcases h with rfl | rfl
  · simpa [zero_pow m.ne'] using pair_scale hd 0 y 0 1
  · simpa [zero_pow l.ne'] using pair_scale hd x 0 1 0

/-- Independent changes of representatives preserve the final comparison
in the matrix recursion used by the decision procedure. -/
theorem pairLaw_scale_iff (hd : 0 < d) (x y : Mat ℚ d) (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let scaled := pairLaw (· * ·) d (B d - 1) (a • x) (b • y)
    let orig := pairLaw (· * ·) d (B d - 1) x y
    scaled.1 = scaled.2 ↔ orig.1 = orig.2 := by
  have eval (u v : Mat ℚ d) :
      wordValue (pair d).1 u v = wordValue (pair d).2 u v ↔
      (pairLaw (· * ·) d (B d - 1) u v).1 = (pairLaw (· * ·) d (B d - 1) u v).2 :=
    realize (fun t => if t then v else u)
  exact (eval _ _).symm.trans ((pair_scale_iff hd x y a b ha hb).trans (eval x y))

#print axioms pair_bidegree
#print axioms word_scale
#print axioms pair_scale
#print axioms pair_scale_iff
#print axioms pair_zero
#print axioms pairLaw_scale_iff

end FastLaw
