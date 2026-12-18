import BinaryBound

namespace InfiniteGrowth
open WG.Public WG.Journal

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

def Alternative (K V : Type) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ s : ℕ, 0 < s → ∀ A : Fin s → Module.End K V,
    (Weak (fun n => (ball A n).ncard) ↔ ¬ Free A) ∧ (¬ Free A ↔ Law A)

theorem by_embedding {d : ℕ} (hd : 0 < d)
    (e : Module.End K V → Matrix (Fin d) (Fin d) K)
    (mul : ∀ x y, e (x*y) = e x * e y) (inj : Function.Injective e) :
    Alternative K V := by
  intro s hs A
  let B := e ∘ A
  have eq (n : ℕ) : (ball B n).ncard = (ball A n).ncard := by
    rw [← imageBall B A e mul (fun _ => rfl) n,Set.ncard_image_of_injective _ inj]
  obtain ⟨_,nf,id⟩ := WG.Public.transfer (m := (· * ·)) (n := (· * ·)) (A := B) (B := A)
    e mul (fun _ _ h => inj h) (fun _ => rfl)
  rw [free_iff, free_iff] at nf
  rw [law_iff, law_iff] at id
  obtain ⟨slow,law⟩ := WG.Public.matrix B hd hs
  have sl := (WG.Journal.real_ball_iff B).trans (slow.trans nf)
  simp only [WG.Journal.Subexp,eq] at sl
  exact ⟨sl,nf.symm.trans (law.trans id)⟩

theorem finite_alternative (h : FiniteDimensional K V) : Alternative K V := by
  by_cases trivial : Subsingleton V
  · exact by_embedding (K:=K) (V:=V) (d:=1) (by decide) (fun _ => 1)
      (fun _ _ => (one_mul _).symm) (fun _ _ _ => LinearMap.ext (fun _ => Subsingleton.elim _ _))
  · have ne : Nontrivial V := not_subsingleton_iff_nontrivial.mp trivial
    let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K V)
    exact by_embedding Module.finrank_pos e (map_mul e) e.injective

#check finite_alternative
#print axioms by_embedding
#print axioms finite_alternative
end InfiniteGrowth
