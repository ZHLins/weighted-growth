import Shears

namespace FastLaw.Box
open Hom (Mat)

variable {r : ℕ}

/-- The diagonal blocks are tracked by two independent rotation counts.
No bound is imposed on the rectangular block. -/
def triangular (a b : ℕ) (X : Mat ℚ r) : Block r :=
  Matrix.fromBlocks (perm (finRotate r ^ a)) X 0 (perm (finRotate r ^ b))

theorem triangular_mul (a b c d : ℕ) (X Y : Mat ℚ r) :
    triangular a b X * triangular c d Y =
      triangular (a+c) (b+d) (perm (finRotate r ^ a) * Y + X * perm (finRotate r ^ d)) := by
  simp only [triangular, Matrix.fromBlocks_multiply, mul_zero, zero_mul,
    add_zero, zero_add, perm_mul, pow_add]

theorem triangular_pow (a b : ℕ) (X : Mat ℚ r) (k : ℕ) :
    ∃ Y : Mat ℚ r, triangular a b X ^ k = triangular (a*k) (b*k) Y := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [triangular, pow_zero, mul_zero, perm_one, Matrix.fromBlocks_one]
  | succ k ih =>
    obtain ⟨Y,h⟩ := ih
    rw [pow_succ, h, triangular_mul, Nat.mul_succ, Nat.mul_succ]
    exact ⟨_, rfl⟩

theorem triangular_rth (a b : ℕ) (X : Mat ℚ r) :
    ∃ Y : Mat ℚ r, triangular a b X ^ r = shear Y := by
  obtain ⟨Y,h⟩ := triangular_pow a b X r
  refine ⟨Y, h.trans ?_⟩
  unfold triangular shear
  rw [Nat.mul_comm a r, Nat.mul_comm b r, pow_mul, pow_mul, rotate_pow,
    one_pow, one_pow, perm_one]

theorem triangular_mem (hr : 0 < r) (M : Mat ℚ (r+r))
    (h : M ∈ Subsemigroup.closure (Set.range (gen r hr))) :
    ∃ (a b : ℕ) (X : Mat ℚ r), M = pack r (triangular a b X) := by
  induction h using Subsemigroup.closure_induction with
  | mem M h =>
    obtain ⟨i,rfl⟩ := h
    unfold gen base
    split
    · exact ⟨1, 0, 0, by simp only [diag, triangular, pow_one, pow_zero]⟩
    split
    · exact ⟨0, 1, 0, by simp only [diag, triangular, pow_one, pow_zero]⟩
    exact ⟨0, 0, Matrix.single ⟨0,hr⟩ ⟨0,hr⟩ 1,
      by simp only [shear, triangular, pow_zero, perm_one]⟩
  | mul M N _ _ ih jh =>
    obtain ⟨a,b,X,rfl⟩ := ih
    obtain ⟨c,d,Y,rfl⟩ := jh
    rw [← map_mul, triangular_mul]
    exact ⟨_, _, _, rfl⟩

theorem power_shear (hr : 0 < r) (M : Mat ℚ (r+r))
    (h : M ∈ Subsemigroup.closure (Set.range (gen r hr))) :
    ∃ X : Mat ℚ r, M ^ r = pack r (shear X) := by
  obtain ⟨a,b,Z,rfl⟩ := triangular_mem hr M h
  obtain ⟨X,e⟩ := triangular_rth a b Z
  exact ⟨X, by rw [← map_pow, e]⟩

theorem powers_commute (hr : 0 < r) (M N : Mat ℚ (r+r))
    (hM : M ∈ Subsemigroup.closure (Set.range (gen r hr)))
    (hN : N ∈ Subsemigroup.closure (Set.range (gen r hr))) :
    M ^ r * N ^ r = N ^ r * M ^ r := by
  obtain ⟨X,hx⟩ := power_shear hr M hM
  obtain ⟨Y,hy⟩ := power_shear hr N hN
  rw [hx, hy, ← map_mul, ← map_mul, shear_mul, shear_mul, add_comm X Y]

/-- The law x^r y^r = y^r x^r holds on the entire generated semigroup. -/
theorem shear_law (r : ℕ) (hr : 0 < r) : WG.Public.Law (gen r hr) := by
  refine ⟨List.replicate r false ++ List.replicate r true,
    List.replicate r true ++ List.replicate r false, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro p hp
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    exact powers_commute hr _ _ (hp false) (hp true)
  all_goals
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [List.replicate_succ]

theorem slow (r : ℕ) (hr : 0 < r) : FastLaw.Slow (gen r hr) := by
  have h := WG.Public.matrix (gen r hr) (by omega) (by decide)
  exact (h.1.trans h.2).mpr (shear_law r hr)

#print axioms triangular_mul
#print axioms triangular_pow
#print axioms triangular_rth
#print axioms triangular_mem
#print axioms power_shear
#print axioms powers_commute
#print axioms shear_law
#print axioms slow
end FastLaw.Box
