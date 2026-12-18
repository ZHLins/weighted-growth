import RunPolynomial

namespace LawBound
open Constants

theorem flipped_count (w : List Bool) : (w.map Bool.not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

theorem flipped_ne {u v : List Bool} (hne : u ≠ v) : u.map Bool.not ≠ v.map Bool.not := by
  intro e
  apply hne
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Bool.not) e

/-- The same family of tests works in both orientations. -/
theorem length_bound {d : ℕ} (hd : 0 < d) {u v : List Bool} (law : Common ℚ d u v)
    (hne : u ≠ v) (S : Finset ℂ)
    (he : ∀ x y : List Bool, Common ℚ d x y → ∀ z ∈ S, (runs x).eval z = (runs y).eval z) :
    2 * S.card ≤ u.length ∧ u.length = v.length := by
  have h := counts_equal hd law
  have k := counts_equal hd (common_flip law)
  have a := roots_bound h hne S (he _ _ law)
  have b := roots_bound k (flipped_ne hne) S (he _ _ (common_flip law))
  have hu := flipped_count u
  have hv := flipped_count v
  omega

#check length_bound
#print axioms length_bound
end LawBound
