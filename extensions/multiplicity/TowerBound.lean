import Budget
import TowerRead
import TowerSlow
import OrderSum
import OrderCertificates

/- The repeated block tests supply a lower bound at every primitive
   root. One maximizes the multiplicity separately at each order. -/
namespace LawBound
open Constants IntermediateField Polynomial
variable {ι : Type*} {d t r : ℕ}

theorem tower_value (hd : 0 < d) {u v : List Bool} (law : Common ℚ d u v)
    (x y : ℂ) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (dim : r * (minpoly ℚ x).natDegree + (minpoly ℚ y).natDegree ≤ d) :
    (X - C (x*y)) ^ r ∣ runs u - runs v := by
  let U := ℚ⟮x⟯
  let V := ℚ⟮y⟯
  let a : U := ⟨x,mem_adjoin_simple_self ℚ x⟩
  let b : V := ⟨y,mem_adjoin_simple_self ℚ y⟩
  let : FiniteDimensional ℚ U := IntermediateField.adjoin.finiteDimensional
    (WG.Spectrum.integralRoot x hx)
  let : FiniteDimensional ℚ V := IntermediateField.adjoin.finiteDimensional
    (WG.Spectrum.integralRoot y hy)
  have ta := lift_torsion a hx
  have tb := lift_torsion b hy
  have hdim : r * Module.finrank ℚ U + Module.finrank ℚ V ≤ d := by
    rw [← rational_degree hx,← rational_degree hy] at dim
    exact dim
  exact tower_dvd (counts_equal hd law) a b tb.isUnit.ne_zero (Module.finBasis ℚ V)
    (fun i => tower_law hd law a b _ ta tb hdim)

theorem order_dvd (hd : 0 < d) {u v : List Bool} (law : Common ℚ d u v)
    (hf : fits d t r) (z : ℂ) (hz : IsPrimitiveRoot z t) :
    (X - C z) ^ r ∣ runs u - runs v := by
  by_cases h : r = 0
  · simp [h]
  have le := depth_ge hf
  rw [hz.eq_orderOf] at le
  obtain ⟨a,b,ha,hb,dim,rfl⟩ := (budget_iff (Nat.pos_of_ne_zero h)).mp le
  exact tower_value hd law a b ha hb dim

theorem weighted_test {u v : List ι} (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (T : Finset ℕ) (w : ℕ → ℕ) (ok : ∀ i ∈ T, fits d i (w i)) :
    2 * (∑ i ∈ T, i.totient * w i) + 4 * (d-1) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨x,y,h,k,hx,hy⟩ := distinct_binary law hne
  have pos (i : ℕ) (hi : i ∈ T) : 0 < i := by
    obtain ⟨m,n,hm,hn,_,rfl,_⟩ := ok i hi
    exact Nat.mul_pos hm hn
  rw [hx,hy]
  exact length_by_order hd h k T w pos
    (fun _ _ e i hi => order_dvd (by omega) e (ok i hi))

theorem tower_length {u v : List ι} (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v) :
    2 * (∑ i ∈ orders d, i.totient * depth d i) + 4 * (d-1) ≤ u.length ∧
    u.length = v.length :=
  weighted_test hd law hne (orders d) (depth d) (fun _ hi => (depth_spec hi).2)

theorem by_orders {u v : List ι} (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (N : ℕ) (cert : OrderCertificate d N) :
    2 * N + 4 * (d-1) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨T,w,ok,sum⟩ := cert
  have h := weighted_test hd law hne T w ok
  omega

#check order_dvd
#check tower_length
#print axioms tower_value
#print axioms order_dvd
#print axioms weighted_test
#print axioms tower_length
#print axioms by_orders
end LawBound
