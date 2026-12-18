import CyclotomicExact
import RecoverValue
import RunPolynomialLength

namespace LawBound
open Constants
noncomputable section

def allowed (d t : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m * n = t ∧
    m.totient + n.totient ≤ d

/-- The range is a finite envelope. Each factor is at most twice d squared. -/
def orders (d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ((2*d^2)^2 + 1)).filter (allowed d)

theorem mem_orders {d t : ℕ} : t ∈ orders d ↔ allowed d t := by
  classical
  rw [orders,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨m,n,_,_,_,rfl,hs⟩ := h
  have bound (a : ℕ) (ha : a.totient ≤ d) : a ≤ 2*d^2 :=
    (WG.Power.twiceSquare a).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  rw [sq (2*d^2)]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (bound m (by omega)) (bound n (by omega)))

theorem test_iff {d : ℕ} {z : ℂ} : realizable d z ↔ orderOf z ∈ orders d := by
  rw [mem_orders]
  exact realizable_iff_order

theorem all_values {d : ℕ} (hd : 0 < d) (x y : List Bool) (law : Common ℚ d x y)
    (z : ℂ) (h : realizable d z) : (runs x).eval z = (runs y).eval z := by
  obtain ⟨a,b,ha,hb,dim,rfl⟩ := h
  exact value_product hd law a b ha hb dim

theorem distinct_binary {ι : Type*} {d : ℕ} {u v : List ι}
    (law : Common ℚ d u v) (hne : u ≠ v) :
    ∃ x y : List Bool, Common ℚ d x y ∧ x ≠ y ∧ u.length = x.length ∧ v.length = y.length := by
  classical
  have ne : ∃ f : ι → Bool, u.map f ≠ v.map f := by
    by_contra! h
    exact hne (WG.Short.binary_maps h)
  obtain ⟨f,hf⟩ := ne
  refine ⟨_,_,?_,hf,(List.length_map f).symm,(List.length_map f).symm⟩
  intro s hs A hA p hp
  rw [List.map_map,List.map_map]
  exact law s hs A hA (p ∘ f) (fun i => hp (f i))

/-- Lower bound using only invertible block tests and positive scalar tests. -/
theorem rational_lower {ι : Type*} {d : ℕ} (hd : 0 < d) {u v : List ι}
    (law : Common ℚ d u v) (hne : u ≠ v) :
    2 * (∑ t ∈ orders d, t.totient) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨x,y,h,k,hx,hy⟩ := distinct_binary law hne
  obtain ⟨S,hS,card⟩ := cyclotomic_count (d:=d) (orders d) (fun _ ht => mem_orders.mp ht)
  rw [hx,hy,← card]
  exact length_bound hd h k S (fun a b hab z hz => all_values hd a b hab z (hS z hz))

#check rational_lower
#print axioms mem_orders
#print axioms test_iff
#print axioms all_values
#print axioms distinct_binary
#print axioms rational_lower
end
end LawBound
