import BridgeSelect
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FastLaw.TM.Bridge
open FastLaw.Hom Module
variable {d a r : ℕ}

/-- A padding argument avoids any exact-rank requirement. -/
theorem padding (q r : ℕ) (h : q ≤ r) :
    ∃ P : (Fin q → ℚ) →ₗ[ℚ] Fin r → ℚ, ∃ T : (Fin r → ℚ) →ₗ[ℚ] Fin q → ℚ,
      ∀ x, T (P x) = x := by
  let P : (Fin q → ℚ) →ₗ[ℚ] Fin r → ℚ :=
    { toFun := fun x i => if hi : i.val < q then x ⟨i.val,hi⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases e : i.val < q <;> simp [e]
      map_smul' := by
        intro c x
        funext i
        by_cases e : i.val < q <;> simp [e] }
  let T : (Fin r → ℚ) →ₗ[ℚ] Fin q → ℚ :=
    { toFun := fun x i => x (Fin.castLE h i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨P,T,?_⟩
  intro x
  funext i
  simp [P,T]

theorem factor (X : Mat ℚ d) (h : X.rank ≤ r) :
    ∃ C : Matrix (Fin d) (Fin r) ℚ, ∃ R : Matrix (Fin r) (Fin d) ℚ, X = C * R := by
  let W := LinearMap.range X.mulVecLin
  let E := (Module.finBasis ℚ W).equivFun
  obtain ⟨P,T,inv⟩ := padding (finrank ℚ W) r h
  let c := W.subtype.comp (E.symm.toLinearMap.comp T)
  let f := P.comp (E.toLinearMap.comp X.mulVecLin.rangeRestrict)
  refine ⟨LinearMap.toMatrix' c, LinearMap.toMatrix' f,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  change X.mulVecLin x = (E.symm (T (P (E (X.mulVecLin.rangeRestrict x))))).val
  rw [inv,E.symm_apply_apply]
  rfl

theorem factors (A : Fin a → Mat ℚ d) (h : ∀ i, (A i).rank ≤ r) :
    ∃ C : Fin a → Matrix (Fin d) (Fin r) ℚ, ∃ R : Fin a → Matrix (Fin r) (Fin d) ℚ,
      ∀ i, A i = C i * R i := by
  choose C R fac using fun i => factor (A i) (h i)
  exact ⟨C,R,fac⟩

theorem small_rank (A : Fin a → Mat ℚ d) (h : ∀ i, (A i).rank ≤ r) (m : ℕ) :
    Good A m (a*a*bound r m) (select A m (reject m)) := by
  obtain ⟨C,R,fac⟩ := factors A h
  exact all_ranks A C R fac m

theorem small_rank_probes (A : Fin a → Mat ℚ d) (h : ∀ i, (A i).rank ≤ r) (hr : 0 < r) :
    (LocalCut.probes A r).length ≤ a*a*2^(6*r^3) + 1 ∧
      ∀ X ∈ LocalCut.probes A r, ∃ w : List (Fin a), w.length ≤ a*a*2^(6*r^3) ∧
        (w.map A).prod = X := by
  have hcap : a*a*capacity r ≤ a*a*2^(6*r^3) :=
    Nat.mul_le_mul_left _ ((cap_le r).trans (N_tight r hr))
  have t := small_rank A h (degree r)
  refine ⟨Nat.succ_le_succ (t.1.trans hcap),?_⟩
  intro X mem
  rcases List.mem_cons.mp mem with rfl | prev
  · exact ⟨[],by simp,by simp⟩
  obtain ⟨w,_,le,eq⟩ := t.2.1 _ prev
  exact ⟨w,le.trans hcap,eq⟩

#print axioms padding
#print axioms factor
#print axioms factors
#print axioms small_rank
#print axioms small_rank_probes
end FastLaw.TM.Bridge
