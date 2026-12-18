import GenericRows
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace FastLaw.TM.Hidden
open FastLaw.Hom LocalCut Detect GenericRows

variable {a d r : ℕ} {K : Type} [Field K] [Algebra ℚ K]

private theorem expand (X : Mat ℚ d) :
    (∑ u, ∑ v, X u v • (Matrix.single u v 1 : Mat ℚ d)) = X := by
  ext u v
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]

private theorem linear (L : Mat ℚ d →ₗ[ℚ] ℚ) :
    (fun X => L X) ∈ space ℚ d 1 := by
  have eq : (fun X => L X) =
      ∑ u, ∑ v, L (Matrix.single u v 1) • (fun X : Mat ℚ d => X u v) := by
    funext X
    conv_lhs => rw [← expand X]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq]
  exact (space ℚ d 1).sum_mem (fun u _ =>
    (space ℚ d 1).sum_mem (fun v _ => (space ℚ d 1).smul_mem _ (entry u v)))

set_option maxHeartbeats 1200000 in
/-- A rational linear functional of the product of two extension-valued
linear forms is a rational quadratic form. -/
theorem product_form (F G : Mat ℚ d →ₗ[ℚ] K) (τ : Module.Dual ℚ K) :
    (fun X => τ (F X * G X)) ∈ space ℚ d 2 := by
  let L (u v : Fin d) := τ.comp ((LinearMap.mul ℚ K (F (Matrix.single u v 1))).comp G)
  have eq : (fun X => τ (F X * G X)) =
      ∑ u, ∑ v, (fun X : Mat ℚ d => X u v * L u v X) := by
    funext X
    conv_lhs => arg 2; lhs; rw [← expand X]
    simp only [map_sum,map_smul,Finset.sum_apply,Finset.sum_mul,smul_mul_assoc,smul_eq_mul]
    rfl
  rw [eq]
  apply (space ℚ d 2).sum_mem
  intro u _
  apply (space ℚ d 2).sum_mem
  intro v _
  exact multiply (entry (K := ℚ) u v) (linear (L u v))

/-- Rational probes suffice for arbitrary field extensions, with no
finite-degree requirement on the extension. -/
theorem transfer (A : Fin a → Mat ℚ d) (F G : Mat ℚ d →ₗ[ℚ] K)
    (test : ∀ X ∈ MonoRows.quadratic A, F X * G X = 0)
    (w : List (Fin a)) : F (val A w) * G (val A w) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro τ
  have ho := (MonoRows.quad_spec A).2.2 w
  rw [one_mul] at ho
  apply Seed.eval_zero (B:={x | x ∈ MonoRows.quadratic A}) (product_form F G τ) _ _ ho
  intro X mem
  rw [test X mem,map_zero]

/-- The same basis is used for every word, including the empty word. -/
noncomputable def conjugate (P Q : Mat K r) (M : Mat ℚ r) :=
  P * M.map (algebraMap ℚ K) * Q

noncomputable def form (C : Rect ℚ d r) (R : Rect ℚ r d)
    (P Q : Mat K r) (i j : Fin r) : Mat ℚ d →ₗ[ℚ] K where
  toFun X := conjugate P Q (R*X*C) i j
  map_add' X Y := by
    simp only [conjugate,Matrix.add_mul,Matrix.mul_add,Matrix.map_add _ (map_add _),
      Matrix.add_apply]
  map_smul' t X := by
    have h (x : ℚ) : algebraMap ℚ K (t • x) = t • algebraMap ℚ K x := by
      rw [smul_eq_mul,map_mul,Algebra.smul_def]
    simp only [conjugate,Matrix.smul_mul,Matrix.mul_smul,Matrix.map_smul _ t h,
      Matrix.smul_apply,RingHom.id_apply]

theorem sparse_all (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (P Q : Mat K r)
    (test : ∀ X ∈ MonoRows.quadratic A, Sparse (conjugate P Q (R*X*C)))
    (w : List (Fin a)) : Sparse (conjugate P Q (localValue A C R w)) := by
  intro i j k hx hy
  by_contra ne
  apply mul_ne_zero hx hy
  apply transfer A (form C R P Q i j) (form C R P Q i k) _ w
  intro X mem
  by_contra bad
  exact ne (test X mem i j k (left_ne_zero_of_mul bad) (right_ne_zero_of_mul bad))

/-- The finite test is exact for each proposed basis. -/
theorem sparse_iff (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (P Q : Mat K r) :
    (∀ X ∈ MonoRows.quadratic A, Sparse (conjugate P Q (R*X*C))) ↔
      ∀ w : List (Fin a), Sparse (conjugate P Q (localValue A C R w)) := by
  refine ⟨sparse_all A C R P Q, ?_⟩
  intro all X mem
  obtain ⟨w,_,e⟩ := (MonoRows.quad_spec A).2.1 X mem
  rw [one_mul] at e
  rw [← e]
  exact all w

noncomputable def transport (P Q : Mat K r) (hpq : P*Q = 1) (hqp : Q*P = 1) :
    Mat ℚ r →* Mat K r where
  toFun := conjugate P Q
  map_one' := by rw [conjugate, Matrix.map_one _ (map_zero _) (map_one _),mul_one,hpq]
  map_mul' X Y := by
    simp only [conjugate,Matrix.map_mul,mul_assoc]
    rw [← mul_assoc Q P,hqp,one_mul]

theorem transport_injective (P Q : Mat K r) (hpq : P*Q = 1) (hqp : Q*P = 1) :
    Function.Injective (transport P Q hpq hqp) := by
  have recover (M : Mat ℚ r) : Q * transport P Q hpq hqp M * P = M.map (algebraMap ℚ K) := by
    change Q * (P * M.map (algebraMap ℚ K) * Q) * P = _
    simp only [mul_assoc,hqp,mul_one]
    rw [← mul_assoc,hqp,one_mul]
  intro X Y e
  have s := (recover X).symm.trans ((congrArg (fun M => Q*M*P) e).trans (recover Y))
  ext i j
  exact (algebraMap ℚ K).injective (congrArg (fun M => M i j) s)

theorem no_free (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (P Q : Mat K r) (hpq : P*Q = 1) (hqp : Q*P = 1)
    (test : ∀ X ∈ MonoRows.quadratic A, Sparse (conjugate P Q (R*X*C)))
    (w : Bool → List (Fin a)) : ¬ FreePair (fun b => localValue A C R (w b)) := by
  let p := fun b => localValue A C R (w b)
  let f := transport P Q hpq hqp
  intro free
  apply GenericRows.no_free (f ∘ p) (fun b => sparse_all A C R P Q test (w b))
  intro u v hu hv e
  apply free u v hu hv
  apply transport_injective P Q hpq hqp
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact e

/-- Each discarded generator may use its own basis over the common
extension. There are no assumptions on the ranks of the retained letters. -/
theorem prune (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Rect ℚ d r) (R : Fin a → Rect ℚ r d)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    (test : ∀ i, i ∉ B → ∃ P Q : Mat K r, P*Q = 1 ∧ Q*P = 1 ∧
      ∀ X ∈ MonoRows.quadratic A, Sparse (conjugate P Q (R i*X*C i))) :
    WG.Public.Free A ↔
      ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p := by
  refine ⟨fun h => ?_,retained_lift A B⟩
  rcases cut A B C R fac h with keep | ⟨i,hi,w,free⟩
  · exact keep
  obtain ⟨P,Q,hpq,hqp,good⟩ := test i hi
  exact (no_free A (C i) (R i) P Q hpq hqp good w free).elim

#print axioms product_form
#print axioms transfer
#print axioms sparse_all
#print axioms sparse_iff
#print axioms transport_injective
#print axioms no_free
#print axioms prune
end FastLaw.TM.Hidden
