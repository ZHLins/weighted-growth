import Prune

namespace FastLaw.TM.Residual
open FastLaw.Hom FastLaw.TM.LocalCut
variable {n a t N : ℕ}

/-- Every entry of a linear readout from the state space is homogeneous
of degree one, independently of how the readout is represented. -/
theorem linear_entry (L : Mat ℚ n →ₗ[ℚ] Mat ℚ t) (i j : Fin t) :
    (fun X => L X i j) ∈ space ℚ n 1 := by
  let E (u v : Fin n) : Mat ℚ n := Matrix.single u v 1
  have expand (X : Mat ℚ n) : (∑ u, ∑ v, X u v • E u v) = X := by
    ext u v
    simp [Matrix.sum_apply,E,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]
  have eq : (fun X => L X i j) =
      ∑ u, ∑ v, (L (E u v) i j) • (fun X : Mat ℚ n => X u v) := by
    funext X
    conv_lhs => rw [← expand X]
    simp [map_sum,Matrix.sum_apply,Matrix.smul_apply,Finset.sum_apply,mul_comm]
  rw [eq]
  exact (space ℚ n 1).sum_mem (fun u _ =>
    (space ℚ n 1).sum_mem (fun v _ => (space ℚ n 1).smul_mem _ (entry u v)))

def table (G : Fin a → Mat ℚ n) (Z : Mat ℚ n) (t : ℕ) :=
  Seed.probes G Z (degree t) (bound n (degree t))

theorem transfer {G : Fin a → Mat ℚ n} {Z : Mat ℚ n} {T : List (Mat ℚ n)}
    (L : Mat ℚ n →ₗ[ℚ] Mat ℚ t) (ht : 0 < t)
    (cover : Seed.Spans G Z (degree t) T)
    (test : ∀ X ∈ T, ∀ Y ∈ T, ¬ Fails (fun b => L (if b then Y else X)))
    (w : Bool → List (Fin a)) : ¬ Fails (fun b => L (Z * ((w b).map G).prod)) := by
  let q := fun b => Z * ((w b).map G).prod
  let p := fun X Y : Mat ℚ n => fun b : Bool => L (if b then Y else X)
  have e : (fun b => L (Z * ((w b).map G).prod)) = p (q false) (q true) := by
    funext b; cases b <;> rfl
  rw [e]
  intro h
  apply h
  refine Seed.vary cover ht false (fun X => p X (q true)) ?_ ?_ (w false)
  · intro b i j
    cases b
    · exact linear_entry L i j
    · exact constant (K:=ℚ) (d:=n) (L (q true) i j)
  intro X hx
  refine Seed.vary cover ht true (p X) ?_ (fun Y hy => not_not.mp (test X hx Y hy)) (w true)
  intro b i j
  cases b
  · exact constant (K:=ℚ) (d:=n) (L X i j)
  · exact linear_entry L i j

/-- A bound on the state lift rank gives the exact finite test for
an arbitrary linear readout. The words include the empty continuation. -/
theorem test_cap (G : Fin a → Mat ℚ n) (Z : Mat ℚ n)
    (L : Mat ℚ n →ₗ[ℚ] Mat ℚ t) (ht : 0 < t)
    (cap : Seed.Cap G Z (degree t) N) :
    (∀ X ∈ Seed.probes G Z (degree t) N, ∀ Y ∈ Seed.probes G Z (degree t) N,
      ¬ Fails (fun b => L (if b then Y else X))) ↔
      ∀ w : Bool → List (Fin a), ¬ Fails (fun b => L (Z * ((w b).map G).prod)) := by
  have spec := cap.start
  refine ⟨transfer L ht spec.2.2, ?_⟩
  intro h X hx Y hy
  obtain ⟨u,_,eu⟩ := spec.2.1 X hx
  obtain ⟨v,_,ev⟩ := spec.2.1 Y hy
  let w : Bool → List (Fin a) := fun b => if b then v else u
  have e : (fun b => L (Z * ((w b).map G).prod)) = (fun b : Bool => L (if b then Y else X)) := by
    funext b
    cases b <;> simp [w,eu,ev]
  exact e ▸ h w

theorem finite_test (G : Fin a → Mat ℚ n) (Z : Mat ℚ n)
    (L : Mat ℚ n →ₗ[ℚ] Mat ℚ t) (ht : 0 < t) :
    (∀ X ∈ table G Z t, ∀ Y ∈ table G Z t,
      ¬ Fails (fun b => L (if b then Y else X))) ↔
      ∀ w : Bool → List (Fin a), ¬ Fails (fun b => L (Z * ((w b).map G).prod)) :=
  test_cap G Z L ht (fun B _ => poolSize _ B)

#print axioms linear_entry
#print axioms transfer
#print axioms test_cap
#print axioms finite_test
end FastLaw.TM.Residual
