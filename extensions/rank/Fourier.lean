import BridgeRank

namespace FastLaw.TM.Fourier
open FastLaw.Hom Module
variable {d m q : ℕ}

abbrev Cube (m q : ℕ) := (Fin m × Fin q) → Bool
abbrev Choice (m q : ℕ) := Fin m → Fin q

def sign (b : Bool) : ℚ := if b then 1 else -1

def chi (f : Choice m q) (σ : Cube m q) : ℚ := ∏ i, sign (σ (i,f i))

def flip (p : Fin m × Fin q) : Cube m q ≃ Cube m q where
  toFun σ x := if x = p then !(σ x) else σ x
  invFun σ x := if x = p then !(σ x) else σ x
  left_inv σ := by funext x; by_cases h : x = p <;> simp [h]
  right_inv σ := by funext x; by_cases h : x = p <;> simp [h]

theorem flip_chi (f : Choice m q) (i : Fin m) (σ : Cube m q) :
    chi f (flip (i,f i) σ) = -chi f σ := by
  unfold chi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => sign (σ (j,f j))) (Finset.mem_univ i)]
  have h : sign ((flip (i,f i) σ) (i,f i)) = -sign (σ (i,f i)) := by
    simp [flip,sign]
    cases σ (i,f i) <;> simp
  rw [h,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp [flip,(Finset.mem_erase.mp hj).1]

theorem flip_other (g : Choice m q) (i : Fin m) (a : Fin q) (h : g i ≠ a)
    (σ : Cube m q) : chi g (flip (i,a) σ) = chi g σ := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases e : j = i
  · simp [flip,e,h]
  simp [flip,e]

theorem orthogonal (f g : Choice m q) (ne : f ≠ g) :
    (∑ σ, chi f σ * chi g σ) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have eq := Equiv.sum_comp (flip (i,f i)) (fun σ => chi f σ * chi g σ)
  simp only [flip_chi,flip_other g i (f i) (Ne.symm hi),neg_mul,Finset.sum_neg_distrib] at eq
  linarith

theorem diagonal (f : Choice m q) :
    (∑ σ, chi f σ * chi f σ) ≠ 0 := by
  have sq (σ : Cube m q) : chi f σ * chi f σ = 1 := by
    unfold chi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases σ (i,f i) <;> simp [sign]
  simp only [sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast Fintype.card_ne_zero

def term (S : Fin m × Fin q → Slot d) (f : Choice m q) : Sym (Slot d) m :=
  ⟨Finset.univ.val.map (fun i => S (i,f i)),by simp⟩

variable (X : Cube m q → Mat ℚ d) (S : Fin m × Fin q → Slot d)

theorem term_lift (h : ∀ σ p, coord (X σ) (S p) = sign (σ p))
    (f : Choice m q) (σ : Cube m q) : lift m (X σ) (term S f) = chi f σ := by
  change ((Finset.univ.val.map (fun i => S (i,f i))).map (coord (X σ))).prod = chi f σ
  simp only [Multiset.map_map,Function.comp_def,h]
  rfl

def coeff (f : Choice m q) : Vec d m := ∑ σ, chi f σ • lift m (X σ)

theorem coeff_eval (h : ∀ σ p, coord (X σ) (S p) = sign (σ p))
    (f g : Choice m q) : coeff X f (term S g) = ∑ σ, chi f σ * chi g σ := by
  simp only [coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term_lift X S h]

theorem independent (h : ∀ σ p, coord (X σ) (S p) = sign (σ p)) :
    LinearIndependent ℚ (coeff X) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc g
  have eq := congrFun hc (term S g)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,coeff_eval X S h] at eq
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)] at eq
  · exact (mul_eq_zero.mp eq).resolve_right (diagonal g)
  · intro f _ ne
    rw [orthogonal f g ne,mul_zero]

theorem rank (h : ∀ σ p, coord (X σ) (S p) = sign (σ p)) :
    q^m ≤ finrank ℚ (Submodule.span ℚ (Set.range fun σ => lift m (X σ))) := by
  have le : Submodule.span ℚ (Set.range (coeff X)) ≤
      Submodule.span ℚ (Set.range fun σ => lift m (X σ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    apply Submodule.sum_mem
    intro σ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ,rfl⟩)
  have hr := Submodule.finrank_mono le
  rw [finrank_span_eq_card (independent X S h)] at hr
  simpa [Choice,Fintype.card_fun] using hr

theorem rank_row (i : Fin d) (j : Fin m × Fin q → Fin d)
    (h : ∀ σ p, X σ i (j p) = if σ p then 1 else -1) :
    q^m ≤ finrank ℚ (Submodule.span ℚ (Set.range fun σ => lift m (X σ))) :=
  rank X (fun p => (i,j p)) h

theorem rank_pool (h : ∀ σ p, coord (X σ) (S p) = sign (σ p))
    (B : List (Mat ℚ d)) (cov : ∀ σ, lift m (X σ) ∈ pool m B) :
    q^m ≤ B.length := by
  have le : Submodule.span ℚ (Set.range fun σ => lift m (X σ)) ≤ pool m B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    exact cov σ
  exact ((rank X S h).trans (Submodule.finrank_mono le)).trans (pool_max B m)

theorem rank_samples (h : ∀ σ p, coord (X σ) (S p) = sign (σ p))
    (B : List (Mat ℚ d)) (cov : ∀ σ,
      sample m (X σ) ∈ Submodule.span ℚ (sample m '' {Y | Y ∈ B})) :
    q^m ≤ B.length := by
  apply rank_pool X S h B
  intro σ
  have le : Submodule.map (project d m) (Submodule.span ℚ (sample m '' {Y | Y ∈ B})) ≤
      pool m B := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
    exact List.mem_map.mpr ⟨Y,hy,rfl⟩
  exact le ⟨_,cov σ,rfl⟩

#print axioms orthogonal
#print axioms diagonal
#print axioms independent
#print axioms rank
#print axioms rank_row
#print axioms rank_pool
#print axioms rank_samples
end FastLaw.TM.Fourier
