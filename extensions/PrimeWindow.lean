import AffineSeparation

/- For a primitive root of prime order p in characteristic zero, the first
   collision between two distinct positive words occurs exactly at length p. -/
namespace Constants
open FieldBoundary Polynomial
noncomputable section
variable {K : Type} [Field K]

theorem digits_degree (w : List Bool) : (digits K w).natDegree ≤ w.length - 1 := by
  induction w with
  | nil => simp [digits_nil]
  | cons b w ih =>
    cases w with
    | nil => cases b <;> simp [digits_nil,digits_cons]
    | cons c t =>
      rw [digits_cons]
      apply (natDegree_add_le _ _).trans
      refine max_le (by cases b <;> simp) (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      simp only [List.length_cons] at *
      omega

theorem digits_aeval [CharZero K] (z : K) (w : List Bool) :
    aeval z (digits ℚ w) = eval z (digits K w) := by
  induction w with
  | nil => simp [digits_nil]
  | cons b t ih =>
    cases b <;> simp [digits_cons, ih]

/-- In the range of lengths below p, equality of multipliers forces equal
    lengths. A nonzero difference of the translation polynomials would have
    degree strictly smaller than the minimal polynomial of z. -/
theorem prime_window [CharZero K] {p : ℕ} (hp : p.Prime) {z : K}
    (prim : IsPrimitiveRoot z p) (hz : IsOfFinOrder z) :
    Set.InjOn (fun w : List Bool => (w.map (letter z hz)).prod) {w | w.length < p} := by
  intro u hu v hv he
  change u.length < p at hu
  change v.length < p at hv
  obtain ⟨hl, hd⟩ := collision_eval hz he
  rw [eval_pow, eval_pow, eval_X] at hl
  have len := prim.pow_inj hu hv hl
  apply digits_injective (K := ℚ) len
  by_contra bad
  have hv0 : aeval z (digits ℚ u - digits ℚ v) = 0 := by
    rw [map_sub, digits_aeval, digits_aeval, hd, sub_self]
  have lb := natDegree_le_of_dvd (minpoly.dvd ℚ z hv0) (sub_ne_zero.mpr bad)
  rw [← cyclotomic_eq_minpoly_rat prim hp.pos, natDegree_cyclotomic,
    Nat.totient_prime hp] at lb
  have ub := (natDegree_sub_le (digits ℚ u) (digits ℚ v)).trans
    (max_le_max (digits_degree _) (digits_degree _))
  have := hp.two_le
  omega

theorem digit_sum (z : K) (n : ℕ) :
    (z - 1) * eval z (digits K (List.replicate n true)) = z ^ n - 1 := by
  induction n with
  | zero => simp [digits_nil]
  | succ n ih =>
    rw [List.replicate_succ, digits_cons, eval_add, eval_C, eval_mul, eval_X, pow_succ]
    simp only [ite_true]
    linear_combination z * ih

/-- The two constant positive words collide at the endpoint, independently
    of characteristic and without requiring the order to be prime. -/
theorem endpoint_collision {p : ℕ} (hp : 1 < p) {z : K}
    (prim : IsPrimitiveRoot z p) (hz : IsOfFinOrder z) :
    List.replicate p false ≠ List.replicate p true ∧
      ((List.replicate p false).map (letter z hz)).prod =
      ((List.replicate p true).map (letter z hz)).prod := by
  have hf (n : ℕ) : digits K (List.replicate n false) = 0 := by
    induction n with
    | zero => simp [digits_nil]
    | succ n ih => simp [List.replicate_succ, digits_cons, ih]
  have ht := digit_sum z p
  rw [prim.pow_eq_one, sub_self] at ht
  have ht0 := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (prim.ne_one hp))
  constructor
  · cases p with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  · apply Subtype.ext
    rw [product_formula, product_formula, hf, eval_zero, ht0, List.length_replicate,
      List.length_replicate]

#check prime_window
#check endpoint_collision
#print axioms prime_window
#print axioms endpoint_collision
end
end Constants
