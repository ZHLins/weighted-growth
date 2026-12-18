import ShortPower
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

namespace FastLaw
open Polynomial

/-- A power uniform for every collision of two eigenvalues of the same
rational matrix. The predicate also permits the trivial exponent zero. -/
def RationalPeriod (d N : ℕ) : Prop :=
  ∀ (A : Matrix (Fin d) (Fin d) ℚ) (x y : AlgebraicClosure ℚ),
    aeval x A.charpoly = 0 → aeval y A.charpoly = 0 →
    ∀ m : ℕ, 0 < m → x^m = y^m → x^N = y^N

variable {d N : ℕ}

/-- Multiplication by the residue class of X in the power basis realizes
any monic polynomial, with no irreducibility assumption. -/
theorem realize_monic {P : ℚ[X]} (hP : P.Monic) (hd : P.natDegree = d) :
    ∃ A : Matrix (Fin d) (Fin d) ℚ, A.charpoly = P := by
  subst d
  let h := AdjoinRoot.powerBasis hP.ne_zero
  exact ⟨Algebra.leftMulMatrix h.basis h.gen,
    (charpoly_leftMulMatrix h).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hP)⟩

theorem period_on_roots (h : RationalPeriod d N)
    {P : ℚ[X]} (hP : P.Monic) (hd : P.natDegree ≤ d)
    {x y : AlgebraicClosure ℚ} (hx : aeval x P = 0) (hy : aeval y P = 0)
    {m : ℕ} (hm : 0 < m) (eq : x^m = y^m) : x^N = y^N := by
  have mon := hP.mul (monic_X_pow (R:=ℚ) (d - P.natDegree))
  have deg : (P * X^(d - P.natDegree)).natDegree = d := by
    rw [hP.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le hd]
  obtain ⟨A,hA⟩ := realize_monic mon deg
  exact h A x y (by rw [hA,map_mul,hx,zero_mul]) (by rw [hA,map_mul,hy,zero_mul]) m hm eq

theorem ratio_test (h : RationalPeriod d N) {P : ℚ[X]} (hP : P.Monic)
    (hd : P.natDegree ≤ d) {x y z : AlgebraicClosure ℚ}
    (hx : aeval x P = 0) (hy : aeval y P = 0) (ny : y ≠ 0)
    (ratio : x = z*y) {j : ℕ} (hj : 0 < j) (hz : IsPrimitiveRoot z j) : j ∣ N := by
  have eq : x^j = y^j := by rw [ratio,mul_pow,hz.pow_eq_one,one_mul]
  have out := period_on_roots h hP hd hx hy hj eq
  rw [ratio,mul_pow] at out
  exact hz.dvd_of_pow_eq_one N (mul_right_cancel₀ (pow_ne_zero _ ny)
    (out.trans (one_mul _).symm))

theorem shifted_root {j : ℕ} (hj : 0 < j) {z : AlgebraicClosure ℚ}
    (hz : IsPrimitiveRoot z j) :
    aeval (z+1) ((cyclotomic j ℚ).comp (X - C 1)) = 0 := by
  rw [aeval_comp,map_sub,aeval_X,aeval_C,map_one,add_sub_cancel_right,
    cyclotomic_eq_minpoly_rat hz hj]
  exact minpoly.aeval ℚ _

/-- The roots (1+z) and (1+z⁻¹) occur in one translated cyclotomic
polynomial. Their ratio is z, except that order two needs a separate test. -/
theorem necessary (hd : 2 ≤ d) (h : RationalPeriod d N) (j : ℕ) (hj : 0 < j)
    (le : j.totient ≤ d) : j ∣ N := by
  by_cases tiny : j = 2
  · subst j
    have hz : IsPrimitiveRoot (-1 : AlgebraicClosure ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
    exact ratio_test h (monic_X_pow_sub_C (n:=2) (1:ℚ) (by decide))
      (by rw [natDegree_X_pow_sub_C]; exact hd)
      (x:=-1) (y:=1) (by simp) (by simp) one_ne_zero (mul_one _).symm hj hz
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_root (cyclotomic j (AlgebraicClosure ℚ)) (by
    rw [degree_eq_natDegree (cyclotomic.monic _ _).ne_zero,natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hj).ne')
  have hz := (isRoot_cyclotomic_iff_charZero hj).mp hz'
  have ny : z⁻¹ + 1 ≠ 0 := by
    intro eq
    have a := hz.inv.eq_orderOf
    rw [eq_neg_of_add_eq_zero_left eq] at a
    have b : IsPrimitiveRoot (-1 : AlgebraicClosure ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
    exact tiny (a.trans b.eq_orderOf.symm)
  have eq : z+1 = z*(z⁻¹+1) := by rw [mul_add,mul_inv_cancel₀ (hz.ne_zero hj.ne'),mul_one,add_comm]
  exact ratio_test h ((cyclotomic.monic j ℚ).comp (monic_X_sub_C 1)
    (by rw [natDegree_X_sub_C]; decide))
    (by rw [natDegree_comp,natDegree_cyclotomic,natDegree_X_sub_C,mul_one]; exact le)
    (shifted_root hj hz) (shifted_root hj hz.inv) ny eq hj hz

#check RationalPeriod
#check necessary
#print axioms realize_monic
#print axioms period_on_roots
#print axioms ratio_test
#print axioms shifted_root
#print axioms necessary
end FastLaw
