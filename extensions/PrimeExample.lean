import PrimeWindow
import RealBoundary

namespace Constants

/-- For each prime p the first collision can be placed exactly at p,
    with two invertible real three by three generators. -/
theorem real_prime_window {p : ℕ} (hp : p.Prime) :
    ∃ a : Bool → Square ℝ 3, (∀ i, IsUnit (a i)) ∧ WG.Journal.Subexp (two a) ∧
      (∀ u v : List Bool, u.length < p → v.length < p →
         (u.map a).prod = (v.map a).prod → u = v) ∧
      List.replicate p false ≠ List.replicate p true ∧
      ((List.replicate p false).map a).prod = ((List.replicate p true).map a).prod := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have prim : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let hz := prim.isOfFinOrder hp.ne_zero
  let b := letter z hz
  obtain ⟨ne,eq⟩ := endpoint_collision hp.one_lt prim hz
  refine ⟨affineReal ∘ b,fun i => (Group.isUnit (b i)).map affineReal,
    image_slow (by decide) (by decide) affineReal (two b),?_,ne,?_⟩
  · intro u v hu hv e
    apply prime_window hp prim hz (show u.length < p from hu) (show v.length < p from hv)
    apply affineReal_injective
    change affineReal (u.map b).prod = affineReal (v.map b).prod
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact e
  · have h := congrArg affineReal eq
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map] at h
    exact h

#check real_prime_window
#print axioms real_prime_window
end Constants
