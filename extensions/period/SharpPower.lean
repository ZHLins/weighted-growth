import SharpRatio
import UnitCount
import Commute
import BudgetLower

namespace FastLaw
open Polynomial

/-- Count both powered eigenvalue orbits in a single image of the
characteristic root set. Taking powers can only reduce its size. -/
theorem powered_orbits {E : Type} [Field E] [Algebra ℚ E] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) {x y : E}
    (hx : aeval x A.charpoly = 0) (hy : aeval y A.charpoly = 0) (n : ℕ) :
    (orb (x^n) ∪ orb (y^n)).Finite ∧ (orb (x^n) ∪ orb (y^n)).ncard ≤ d := by
  let R := A.charpoly.rootSet E
  let f := fun z : E => z^n
  have part {z : E} (h : aeval z A.charpoly = 0) : orb (z^n) ⊆ f '' R := by
    rintro _ ⟨g,rfl⟩
    refine ⟨g z,?_,(map_pow g z n).symm⟩
    exact A.charpoly_monic.mem_rootSet.mpr (by rw [aeval_algHom_apply,h,map_zero])
  have sub := Set.union_subset (part hx) (part hy)
  have fin : R.Finite := A.charpoly.rootSet_finite E
  have bound := A.charpoly.ncard_rootSet_le E
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at bound
  exact ⟨(fin.image f).subset sub,(Set.ncard_le_ncard sub (fin.image f)).trans
    ((Set.ncard_image_le fin).trans bound)⟩

theorem binary_orbits {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E]
    {x y : E} {k d : ℕ} (hz : IsPrimitiveRoot (x/y) (2^(k+1)))
    (fin : (orb x ∪ orb y).Finite) (bound : (orb x ∪ orb y).ncard ≤ d) :
    (2^(k+1)).totient ≤ d := by
  let χ := hz.autToPow ℚ
  have fx : (orb x).Finite := fin.subset Set.subset_union_left
  have fy : (orb y).Finite := fin.subset Set.subset_union_right
  have sur : Function.Surjective χ := surjective_chi hz
  have ca := orbit_card χ sur x
  have cb := orbit_card χ sur y
  have count : Nat.card (ZMod (2^(k+1)))ˣ = (2^(k+1)).totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  rw [count] at ca cb
  have fe : (fiber χ x).ncard = (fiber χ y).ncard := fiber_equal hz
  rw [fe] at ca
  have ffin : (fiber χ y).Finite := fy.subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩)
  have pos : 0 < (fiber χ y).ncard := (Set.ncard_pos ffin).mpr ⟨y,⟨1,rfl⟩⟩
  refine abstract_card k (fiber χ y).ncard (orb x).ncard (orb y).ncard d
    (fixImage χ x) (fixImage χ y) (meet_bound hz fy) pos ca cb
    ((Set.ncard_le_ncard Set.subset_union_left fin).trans bound)
    ((Set.ncard_le_ncard Set.subset_union_right fin).trans bound) ?_ ?_ ?_
  · by_cases dis : Disjoint (orb x) (orb y)
    · rw [Set.ncard_union_eq dis fx fy] at bound
      exact Or.inr bound
    · exact Or.inl (same_image χ dis)
  · intro b hb
    apply charge hz fy
    rintro _ ⟨a,rfl⟩
    exact commute_hit hz a.property hb
  · intro a ha
    apply charge hz fy
    rintro _ ⟨b,rfl⟩
    dsimp only
    rw [mul_comm ((b.val : ZMod (2^(k+1)))-1)]
    exact commute_hit hz ha b.property

theorem binary_degree {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (x y : AlgebraicClosure ℚ)
    (hx : aeval x A.charpoly = 0) (hy : aeval y A.charpoly = 0) (k n : ℕ)
    (hz : IsPrimitiveRoot ((x/y)^n) (2^(k+1))) :
    (2^(k+1)).totient ≤ d := by
  rw [div_pow] at hz
  obtain ⟨fin,bound⟩ := powered_orbits A hx hy n
  exact binary_orbits hz fin bound

theorem period_exact {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    RationalPeriod d N ↔ B d ∣ N := period_iff hd binary_degree N

theorem period_B (d : ℕ) : RationalPeriod d (B d) := period_via d binary_degree

theorem period_lower {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) (per : RationalPeriod d N) :
    2^d ≤ N := (B_lower d).trans (Nat.le_of_dvd hN ((period_exact hd N).mp per))

#check binary_degree
#check period_exact
#check period_B
#check period_lower
#print axioms powered_orbits
#print axioms binary_orbits
#print axioms binary_degree
#print axioms period_exact
#print axioms period_B
#print axioms period_lower
end FastLaw
