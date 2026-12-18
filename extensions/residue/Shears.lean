import ShearCore

namespace FastLaw.Box

variable {r : ℕ}

theorem pack_apply (A : Block r) (i j : Fin r ⊕ Fin r) :
    pack r A (finSumFinEquiv i) (finSumFinEquiv j) = A i j := by
  change A (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem binary (r : ℕ) (hr : 0 < r) : ∀ k i j, gen r hr k i j = 0 ∨ gen r hr k i j = 1 := by
  intro k i j
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective i
  obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective j
  unfold gen
  rw [pack_apply]
  unfold base
  split_ifs <;> cases a <;> cases b <;>
    simp only [diag,perm,shear,Matrix.one_apply,Matrix.single,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.of_apply,Matrix.zero_apply] <;>
    first | exact .inl trivial | split_ifs <;> simp

theorem diag_mul (σ τ ρ ν : Equiv.Perm (Fin r)) :
    diag σ τ * diag ρ ν = diag (σ * ρ) (τ * ν) := by
  simp only [diag, Matrix.fromBlocks_multiply, perm_mul, zero_mul, mul_zero, zero_add, add_zero]

theorem perm_single_left (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    perm σ * Matrix.single i j 1 = Matrix.single (σ i) j 1 := by
  ext a b
  by_cases h : b = j
  · subst b
    rw [Matrix.mul_single_apply_same,mul_one]
    simp [perm,Matrix.single,eq_comm]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h,Matrix.single_apply_of_col_ne _ _ (Ne.symm h)]

theorem perm_single_right (τ : Equiv.Perm (Fin r)) (i j : Fin r) :
    Matrix.single i j 1 * perm τ⁻¹ = Matrix.single i (τ j) 1 := by
  ext a b
  by_cases h : a = i
  · subst a
    rw [Matrix.single_mul_apply_same,one_mul]
    change (if j = τ.symm b then (1:ℚ) else 0) = _
    simp [Equiv.eq_symm_apply,Matrix.single]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h,Matrix.single_apply_of_row_ne (Ne.symm h)]

theorem diag_shear (σ τ : Equiv.Perm (Fin r)) (i j : Fin r) :
    diag σ τ * shear (Matrix.single i j 1) * diag σ⁻¹ τ⁻¹ =
      shear (Matrix.single (σ i) (τ j) 1) := by
  simp only [diag,shear,Matrix.fromBlocks_multiply, zero_mul,mul_zero,zero_add,add_zero,
    mul_one,perm_mul,mul_inv_cancel,perm_one,perm_single_left,perm_single_right]

private def realized (hr : 0 < r) (X : Block r) : Prop :=
  pack r X ∈ Subsemigroup.closure (Set.range (gen r hr))

private theorem realized_base (hr : 0 < r) (k : Fin 3) : realized hr (base r hr k) :=
  Subsemigroup.subset_closure ⟨k,rfl⟩

variable {hr : 0 < r}

private theorem realized_mul {X Y : Block r} (x : realized hr X) (y : realized hr Y) :
    realized hr (X*Y) := by
  unfold realized
  rw [map_mul]
  exact Subsemigroup.mul_mem _ x y

private theorem realized_pow {σ τ : Equiv.Perm (Fin r)} (mem : realized hr (diag σ τ))
    {k : ℕ} (hk : 0 < k) : realized hr (diag (σ^k) (τ^k)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n with
  | zero => simpa only [pow_one] using mem
  | succ n ih =>
    rw [pow_succ σ (n+1),pow_succ τ (n+1),← diag_mul]
    exact realized_mul ih mem

private theorem realized_diag (hr : 0 < r) (k m : ℕ) :
    realized hr (diag ((finRotate r)^k) ((finRotate r)^m)) := by
  have a : realized hr (diag (finRotate r) 1) := realized_base hr 0
  have b : realized hr (diag 1 (finRotate r)) := realized_base hr 1
  have ap := realized_pow a (show 0 < r+k by omega)
  have bp := realized_pow b (show 0 < r+m by omega)
  have joint := realized_mul ap bp
  simpa only [diag_mul,one_pow,pow_add,rotate_pow,one_mul,mul_one] using joint

private theorem realized_zero (hr : 0 < r) : realized hr (shear 0) := by
  simpa only [pow_zero,diag,perm_one,shear] using realized_diag hr 0 0

private theorem realized_unit (hr : 0 < r) (i j : Fin r) :
    realized hr (shear (Matrix.single i j 1)) := by
  have u : realized hr (shear (Matrix.single ⟨0,hr⟩ ⟨0,hr⟩ 1)) := realized_base hr 2
  have inv (a : Fin r) : (finRotate r)^(r-a.val) = ((finRotate r)^a.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel a.isLt.le,rotate_pow]
  have b := realized_diag hr (r-i.val) (r-j.val)
  rw [inv i,inv j] at b
  have h := realized_mul (realized_mul (realized_diag hr i.val j.val) u) b
  rwa [diag_shear,rotate_start hr,rotate_start hr] at h

private theorem realized_sum {ι : Type} (hr : 0 < r) (s : Finset ι) (f : ι → Hom.Mat ℚ r)
    (hf : ∀ i, realized hr (shear (f i))) : realized hr (shear (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact realized_zero hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← shear_mul]
    exact realized_mul (hf i) ih

/-- Every nonnegative integral upper-right block occurs, including zero.
Membership uses nonempty products of the three given generators. -/
theorem shear_mem (r : ℕ) (hr : 0 < r) (A : Fin r → Fin r → ℕ) :
    pack r (shear (Matrix.of fun i j => (A i j : ℚ))) ∈
      Subsemigroup.closure (Set.range (gen r hr)) := by
  change realized hr _
  rw [← Matrix.sum_sum_single]
  refine realized_sum hr _ _ fun i => realized_sum hr _ _ fun j => ?_
  induction A i j with
  | zero =>
    rw [Nat.cast_zero,Matrix.single_zero]
    exact realized_zero hr
  | succ n ih =>
    rw [Nat.cast_succ,Matrix.single_add,← shear_mul]
    exact realized_mul ih (realized_unit hr i j)

theorem rich (r : ℕ) (hr : 0 < r) (n : ℕ) :
    ∃ (p : Hom.Slot (r+r)) (q : Fin r × Fin r → Hom.Slot (r+r)),
      ∀ u : Fin r × Fin r → Fin (n+1),
      ∃ X ∈ Subsemigroup.closure (Set.range (gen r hr)),
        Hom.coord X p = 1 ∧ ∀ i, Hom.coord X (q i) = ((u i).val : ℚ) := by
  let L (i : Fin r) := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)) (.inl i)
  let R (j : Fin r) := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)) (.inr j)
  let a : Fin r := ⟨0,hr⟩
  refine ⟨(L a,L a),fun ij => (L ij.1,R ij.2),fun u =>
    ⟨_,shear_mem r hr (fun i j => (u (i,j)).val),?_,?_⟩⟩
  · simp only [Hom.coord,L]
    rw [pack_apply]
    simp only [shear,Matrix.fromBlocks_apply₁₁,Matrix.one_apply_eq]
  · rintro ⟨i,j⟩
    simp only [Hom.coord,L,R]
    rw [pack_apply]
    rfl

#print axioms pack_apply
#print axioms binary
#print axioms diag_mul
#print axioms diag_shear
#print axioms shear_mem
#print axioms rich

end FastLaw.Box
