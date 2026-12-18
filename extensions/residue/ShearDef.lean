import MachineTime
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin

namespace FastLaw.Box

abbrev Block (r : ℕ) := Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ

def perm {r : ℕ} (σ : Equiv.Perm (Fin r)) : Hom.Mat ℚ r :=
  Matrix.of fun i j => if i = σ j then 1 else 0

def pack (r : ℕ) : Block r ≃+* Hom.Mat ℚ (r+r) := Matrix.reindexRingEquiv ℚ finSumFinEquiv

def shear {r : ℕ} (X : Hom.Mat ℚ r) : Block r := Matrix.fromBlocks 1 X 0 1

def diag {r : ℕ} (σ τ : Equiv.Perm (Fin r)) : Block r :=
  Matrix.fromBlocks (perm σ) 0 0 (perm τ)

def base (r : ℕ) (hr : 0 < r) (k : Fin 3) : Block r :=
  if k = 0 then diag (finRotate r) 1
  else if k = 1 then diag 1 (finRotate r)
  else shear (Matrix.single ⟨0,hr⟩ ⟨0,hr⟩ 1)

def gen (r : ℕ) (hr : 0 < r) (k : Fin 3) : Hom.Mat ℚ (r+r) := pack r (base r hr k)

variable {r : ℕ}

theorem perm_one : perm (1 : Equiv.Perm (Fin r)) = 1 := by
  ext i j
  exact Matrix.one_apply.symm

theorem perm_mul (σ τ : Equiv.Perm (Fin r)) : perm σ * perm τ = perm (σ * τ) := by
  ext i j
  simp [Matrix.mul_apply,perm,Equiv.Perm.mul_apply]
  rfl

theorem shear_mul (X Y : Hom.Mat ℚ r) : shear X * shear Y = shear (X+Y) := by
  simp only [shear, Matrix.fromBlocks_multiply, one_mul, mul_one, zero_mul, mul_zero,
    zero_add, add_zero, add_comm Y X]

#print axioms perm_one
#print axioms perm_mul
#print axioms shear_mul

end FastLaw.Box
