import RunPolynomialLength

namespace LawBound
open Polynomial Constants Matrix

theorem transposed_mem {d s : ℕ} (A : Fin s → Square ℚ d) {x : Square ℚ d}
    (hx : x ∈ Subsemigroup.closure (Set.range A)) :
    xᵀ ∈ Subsemigroup.closure (Set.range (transpose ∘ A)) := by
  induction hx using Subsemigroup.closure_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact Subsemigroup.subset_closure ⟨i,rfl⟩
  | mul _ _ _ _ h k =>
    rw [transpose_mul]
    exact Subsemigroup.mul_mem _ k h

theorem reversed_prod {d : ℕ} (p : Bool → Square ℚ d) (w : List Bool) :
    (w.reverse.map p).prodᵀ = (w.map (transpose ∘ p)).prod := by
  rw [transpose_list_prod, List.map_map, List.map_reverse, List.reverse_reverse]

theorem slow_transposed {d s : ℕ} (hd : 0 < d) (hs : 0 < s) (A : Fin s → Square ℚ d)
    (h : WG.Journal.Subexp A) : WG.Journal.Subexp (transpose ∘ A) := by
  have e := WG.Public.matrix A hd hs
  have f := WG.Public.matrix (transpose ∘ A) hd hs
  obtain ⟨u,v,hu,hv,hne,law⟩ := ((WG.Journal.real_ball_iff _).trans (e.1.trans e.2)).mp h
  apply ((WG.Journal.real_ball_iff _).trans (f.1.trans f.2)).mpr
  refine ⟨u.reverse,v.reverse,List.reverse_ne_nil_iff.mpr hu,List.reverse_ne_nil_iff.mpr hv,
    List.reverse_injective.ne hne,?_⟩
  intro p hp
  apply transpose_injective
  rw [reversed_prod,reversed_prod]
  apply law
  intro i
  simpa [Function.comp_def] using transposed_mem (transpose ∘ A) (hp i)

theorem common_reverse {d : ℕ} (hd : 0 < d) {u v : List Bool} (law : Common ℚ d u v) :
    Common ℚ d u.reverse v.reverse := by
  intro s hs A h p hp
  apply transpose_injective
  rw [reversed_prod,reversed_prod]
  exact law _ hs _ (slow_transposed hd hs A h) _ (fun i => transposed_mem A (hp i))

theorem runs_append (w v : List Bool) :
    runs (w ++ v) = runs w + X ^ w.count true * runs v := by
  induction w with
  | nil => simp [runs_nil]
  | cons b w ih =>
    cases b
    · simp [runs_false,ih,add_assoc]
    · simp [runs_true,ih,mul_add,pow_succ',mul_assoc]

/-- Reversal interchanges the two ends of the coefficient list, including
    any zero coefficients up to the total number of copies of true. -/
theorem runs_reverse (w : List Bool) (i j : ℕ) (h : i + j = w.count true) :
    (runs w).coeff i = (runs w.reverse).coeff j := by
  induction w generalizing i j with
  | nil => simp [runs_nil]
  | cons b w ih =>
    rw [List.reverse_cons,runs_append,List.count_reverse]
    cases b
    · simp only [List.count_cons_of_ne (by decide : false ≠ true)] at h
      rw [runs_false,runs_false,runs_nil,add_zero,mul_one,coeff_add,coeff_add,coeff_one,
        coeff_X_pow,ih _ _ h,add_comm]
      by_cases hi : i = 0
      · rw [ite_eq_left hi,ite_eq_left (by omega)]
      · rw [ite_eq_right hi,ite_eq_right (by omega)]
    · rw [List.count_cons_self] at h
      rw [runs_true,runs_true,runs_nil,mul_zero,mul_zero,add_zero]
      cases i with
      | zero =>
        rw [coeff_X_mul_zero]
        have l := runs_degree w.reverse
        rw [List.count_reverse] at l
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      | succ i =>
        rw [coeff_X_mul]
        exact ih _ _ (by omega)

/-- After removing the forced initial zeroes of the difference polynomial,
    its degree still has to account for all the distinct nonzero roots. -/
theorem trimmed_roots_bound {u v : List Bool} (h : u.count true = v.count true)
    (hne : u ≠ v) (S : Finset ℂ) (hS : ∀ z ∈ S, z ≠ 0)
    (he : ∀ z ∈ S, (runs u).eval z = (runs v).eval z) (k : ℕ)
    (hl : ∀ j < k, (runs u).coeff j = (runs v).coeff j)
    (hr : ∀ j < k, (runs u.reverse).coeff j = (runs v.reverse).coeff j) :
    S.card + 2 * k ≤ u.count true := by
  classical
  let P := runs u - runs v
  have hn : P ≠ 0 := fun eq => hne (runs_injective h (sub_eq_zero.mp eq))
  have hd : P.natDegree ≤ u.count true :=
    (natDegree_sub_le _ _).trans (max_le (runs_degree u) ((runs_degree v).trans h.ge))
  have top : P.natDegree + k ≤ u.count true := by
    by_contra! fail
    let j := u.count true - P.natDegree
    have hu : P.natDegree + j = u.count true := by unfold j; omega
    have hv : P.natDegree + j = v.count true := hu.trans h
    apply (leadingCoeff_ne_zero.mpr hn)
    rw [← coeff_natDegree]
    change (runs u - runs v).coeff P.natDegree = 0
    rw [coeff_sub,runs_reverse _ _ _ hu,runs_reverse _ _ _ hv,hr _ (by omega),sub_self]
  have dv : X ^ k ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    change (runs u - runs v).coeff j = 0
    rw [coeff_sub,hl _ hj,sub_self]
  obtain ⟨Q,eq⟩ := dv
  have nq : Q ≠ 0 := fun e => hn (by rw [eq,e,mul_zero])
  have sub : S ⊆ Q.roots.toFinset := by
    intro z hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nq).mpr
    have hzP : P.eval z = 0 := by
      change (runs u - runs v).eval z = 0
      rw [eval_sub,he z hz,sub_self]
    rw [eq,eval_mul,eval_pow,eval_X] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ (hS _ hz))
  have bound := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' Q))
  rw [eq,natDegree_X_pow_mul _ nq] at top
  omega

theorem length_bound_sharp {d : ℕ} (hd : 2 ≤ d) {u v : List Bool} (law : Common ℚ d u v)
    (hne : u ≠ v) (S : Finset ℂ) (hS : ∀ z ∈ S, z ≠ 0)
    (he : ∀ x y : List Bool, Common ℚ d x y → ∀ z ∈ S, (runs x).eval z = (runs y).eval z)
    (hi : ∀ x y : List Bool, Common ℚ d x y →
      ∀ j : ℕ, j < d - 1 → (runs x).coeff j = (runs y).coeff j) :
    2 * S.card + 4 * (d - 1) ≤ u.length ∧ u.length = v.length := by
  have pos : 0 < d := by omega
  have step {x y : List Bool} (hx : Common ℚ d x y) (ne : x ≠ y) :
      S.card + 2 * (d - 1) ≤ x.count true :=
    trimmed_roots_bound (counts_equal pos hx) ne S hS (he _ _ hx) _ (hi _ _ hx)
      (hi _ _ (common_reverse pos hx))
  have a := step law hne
  have b := step (common_flip law) (flipped_ne hne)
  have hu := flipped_count u
  have hv := flipped_count v
  have h := counts_equal pos law
  have k := counts_equal pos (common_flip law)
  omega

#check trimmed_roots_bound
#check length_bound_sharp
#print axioms trimmed_roots_bound
#print axioms length_bound_sharp
#check common_reverse
#check runs_reverse
#print axioms common_reverse
#print axioms runs_reverse
end LawBound
