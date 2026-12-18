import TorsionObstruction
import Mathlib.RingTheory.RootsOfUnity.Complex

/- A complex affine map is a real plane affine map. Homogeneous coordinates
   require one extra real coordinate in addition to the two real coordinates
   of the complex variable. -/
namespace Constants
open Matrix FieldBoundary
noncomputable section

def complexAffineMatrix (z b : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![z.re, -z.im, b.re; z.im, z.re, b.im; 0, 0, 1]

theorem complexAffineMatrix_mul (z b w c : ℂ) :
    complexAffineMatrix (z*w) (z*c+b) =
      complexAffineMatrix z b * complexAffineMatrix w c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexAffineMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem affine_bottom (g : affineTorsion ℂ) :
    g.val.val 1 0 = 0 ∧ g.val.val 1 1 = 1 := by
  obtain ⟨b, a, _, he⟩ := g.property
  rw [he]
  simp [shift, dil, Matrix.mul_apply, Fin.sum_univ_two]

/-- Homogeneous coordinates for complex affine transformations on the real plane. -/
def affineReal : affineTorsion ℂ →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun g := complexAffineMatrix (g.val.val 0 0) (g.val.val 0 1)
  map_one' := by
    change complexAffineMatrix ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexAffineMatrix]
  map_mul' := by
    intro g h
    change complexAffineMatrix ((g.val.val * h.val.val) 0 0)
      ((g.val.val * h.val.val) 0 1) = _
    rw [← complexAffineMatrix_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (affine_bottom h).1, (affine_bottom h).2]

theorem affineReal_injective : Function.Injective affineReal := by
  intro g h eq
  have e₀ : g.val.val 0 0 = h.val.val 0 0 := Complex.ext
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) eq)
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) eq)
  have e₁ : g.val.val 0 1 = h.val.val 0 1 := Complex.ext
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) eq)
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) eq)
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact e₀
  · exact e₁
  · exact (affine_bottom g).1.trans (affine_bottom h).1.symm
  · exact (affine_bottom g).2.trans (affine_bottom h).2.symm

/-- The same representation with its invertible target explicit. -/
def affineRealGL : affineTorsion ℂ →* GL (Fin 3) ℝ := affineReal.toHomUnits

theorem affineRealGL_injective : Function.Injective affineRealGL :=
  fun _ _ h => affineReal_injective (congrArg Units.val h)

/-- Primitive roots of orders 1, 2, ... give an infinite sequence of distinct
    torsion slopes over the complex numbers. -/
theorem complex_torsion_infinite : Set.Infinite {z : ℂ | IsOfFinOrder z} := by
  let z (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / ↑(n+1))
  have prim (n : ℕ) : IsPrimitiveRoot (z n) (n+1) :=
    Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero _)
  have inj : Function.Injective z := by
    intro n m e
    exact Nat.succ.inj (((prim n).eq_orderOf.trans (congrArg orderOf e)).trans
      (prim m).eq_orderOf.symm)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  exact (prim n).isOfFinOrder (Nat.succ_ne_zero _)

#print axioms complex_torsion_infinite
#print axioms affineRealGL_injective
#print axioms complexAffineMatrix_mul
#print axioms affineReal
#print axioms affineReal_injective
end
end Constants
