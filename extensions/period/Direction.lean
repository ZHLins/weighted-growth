import HomSelect

namespace FastLaw.Hom

variable {I : Type*} {K : Type} [Field K] {d m : ℕ}

/-- One factor of the interpolant, obtained from a nonzero minor of
the two flattened matrices. -/
theorem direction_factor (x y : Mat K d) (hy : y ≠ 0) (sep : ∀ a : K, x ≠ a • y) :
    ∃ f ∈ space K d 1, f x ≠ 0 ∧ f y = 0 := by
  have witness : ∃ r s, y r s ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  obtain ⟨r, s, h⟩ := witness
  have minor : ∃ i j, x i j * y r s ≠ x r s * y i j := by
    by_contra! eq
    apply sep (x r s / y r s)
    ext i j
    change x i j = x r s / y r s * y i j
    rw [div_mul_eq_mul_div₀]
    exact (eq_div_iff h).mpr (eq i j)
  obtain ⟨i, j, ne⟩ := minor
  refine ⟨_, (space K d 1).sub_mem
    ((space K d 1).smul_mem (y r s) (entry i j))
    ((space K d 1).smul_mem (y i j) (entry r s)), ?_, ?_⟩
  · change y r s * x i j - y i j * x r s ≠ 0
    rw [mul_comm (y r s), mul_comm (y i j)]
    exact sub_ne_zero.mpr ne
  · change y r s * y i j - y i j * y r s = 0
    exact sub_eq_zero.mpr (mul_comm _ _)

/-- Use one linear form for each point to be annihilated. Spare degree
is filled by powers of a coordinate nonzero at the chosen point. -/
theorem direction_interpolant (v : I → Mat K d) (nz : ∀ i, v i ≠ 0)
    (sep : Pairwise (fun i j => ∀ a : K, v i ≠ a • v j))
    (i : I) (s : Finset I) (hi : i ∉ s) (small : s.card ≤ m) :
    ∃ f ∈ space K d m, f (v i) ≠ 0 ∧ ∀ j ∈ s, f (v j) = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have witness : ∃ a b, v i a b ≠ 0 := by
      by_contra! h
      exact nz i (Matrix.ext h)
    obtain ⟨a, b, h⟩ := witness
    refine ⟨_, monomial (Sym.replicate m (a, b)), ?_, by simp⟩
    simpa [mono, coord, Sym.coe_replicate] using pow_ne_zero m h
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at small
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨hne, hout⟩ := hi
    obtain ⟨g, hg, pos, vanish⟩ := ih (m := n) hout (Nat.le_of_succ_le_succ small)
    obtain ⟨f, hf, here, there⟩ := direction_factor (v i) (v j) (nz j) (sep hne)
    have member : (fun X => g X * f X) ∈ space K d (n + 1) :=
      multiply (n := n) (m := 1) (f := g) (g := f) hg hf
    refine ⟨fun X => g X * f X, member, mul_ne_zero pos here, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hs
    · exact mul_eq_zero_of_right _ there
    · exact mul_eq_zero_of_left (vanish k hs) _

variable [Finite I]

theorem samples_independent (v : I → Mat K d) (small : Nat.card I ≤ m + 1)
    (nz : ∀ i, v i ≠ 0) (sep : Pairwise (fun i j => ∀ a : K, v i ≠ a • v j)) :
    LinearIndependent K (fun i => sample m (v i)) := by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at small
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have size : (Finset.univ.erase i).card ≤ m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨f, hf, pos, van⟩ := direction_interpolant v nz sep i _ (Finset.notMem_erase _ _) size
  have hz := DFunLike.congr_fun h (⟨f, hf⟩ : space K d m)
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at hz
  change ∑ j, c j * f (v j) = 0 at hz
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hz
  · exact (mul_eq_zero.mp hz).resolve_right pos
  · intro j hj hji
    exact mul_eq_zero_of_right _ (van j (Finset.mem_erase.mpr ⟨hji, hj⟩))

theorem directions_independent (v : I → Mat ℚ d) (small : Nat.card I ≤ m + 1)
    (nz : ∀ i, v i ≠ 0) (sep : Pairwise (fun i j => ∀ a : ℚ, v i ≠ a • v j)) :
    LinearIndependent ℚ (fun i (t : Sym (Slot d) m) => mono t (v i)) := by
  exact (samples_independent v small nz sep).map' (project d m)
    (LinearMap.ker_eq_bot.mpr (projectInjective d m))

theorem lifts_independent (v : I → Mat ℚ d) (small : Nat.card I ≤ m + 1)
    (nz : ∀ i, v i ≠ 0) (sep : Pairwise (fun i j => ∀ a : ℚ, v i ≠ a • v j)) :
    LinearIndependent ℚ (fun i => lift m (v i)) :=
  directions_independent v small nz sep

#print axioms direction_factor
#print axioms direction_interpolant
#print axioms samples_independent
#print axioms directions_independent
#print axioms lifts_independent

end FastLaw.Hom
