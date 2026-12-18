import Scaling
import Affine

namespace FastLaw
open Polynomial
variable {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E] [IsAlgClosed E]
    {P : ℚ[X]} {x y : E} {n : ℕ}

/-- A rational polynomial is reduced here when it cannot be written as
a polynomial in X^m for any m greater than one. -/
def ReducedSupport (P : ℚ[X]) : Prop :=
  ∀ m : ℕ, 1 < m → ¬ ∀ i ∈ P.support, m ∣ i

theorem reduced_fix (hp : Irreducible P) (red : ReducedSupport P)
    (hx : aeval x P = 0) (hy : aeval y P = 0)
    (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (σ : E ≃ₐ[ℚ] E) (hs : σ x = x) : σ y = y := by
  have inOrb : y ∈ orb x := by
    rw [orbit_eq_roots hp hx]
    exact (mem_rootSet_of_ne hp.ne_zero).mpr hy
  obtain ⟨τ,ht⟩ := inOrb
  obtain ⟨g,gy,gr,pw⟩ := cyclotomic_shift hn hz τ σ ht hs
  have ny : y ≠ 0 := fun h => hz.ne_zero hn.ne' (by rw [h,div_zero])
  have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,pw⟩).orderOf_pos
  have div := scaling_support hp hy ny pos (IsPrimitiveRoot.orderOf _) g gy gr
  have small : ¬ 1 < orderOf (σ y / y) := fun h => red _ h div
  have eq : orderOf (σ y / y) = 1 := by omega
  have e := pow_orderOf_eq_one (σ y / y)
  rwa [eq,pow_one,div_eq_one_iff_eq ny] at e

theorem reduced_degree (hp : Irreducible P) (red : ReducedSupport P)
    (hx : aeval x P = 0) (hy : aeval y P = 0)
    (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n) : n.totient ∣ P.natDegree := by
  have div := period_dvd_orbit hn hz (reduced_fix hp red hx hy hn hz)
  rw [orbit_eq_roots hp hx,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hp.separable (IsAlgClosed.splits _)] at div
  exact div

#check reduced_degree
#print axioms reduced_fix
#print axioms reduced_degree
end FastLaw
