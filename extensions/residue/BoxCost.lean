import BoxSize
import Shears
import ShearSlow

namespace FastLaw.Box
open Hom TM WG.Tape WG.Gen

theorem lower (r : ℕ) (hr : 0 < r) (xs : List (Mat ℚ (r+r)))
    (h : Covers (gen r hr) (degree (r+r)) {X | X ∈ xs}) :
    2^(4*r^3) ≤ xs.length := by
  obtain ⟨p,q,g⟩ := rich r hr (2^(4*r))
  exact many hr (gen r hr) p q g xs h

def exampleCase (r : ℕ) (hr : 0 < r) := instanceOf r hr (gen r hr)

theorem same (r : ℕ) (hr : 0 < r) : (exampleCase r hr).J = gen r hr := by
  funext k
  let M : Mat ℤ (r+r) := fun i j => if gen r hr k i j = 0 then 0 else 1
  have eq : rational M = gen r hr k := by
    ext i j
    change (M i j : ℚ) = _
    dsimp only [M]
    rcases binary r hr k i j with t|t <;> simp [t]
  change rational (WG.Height.numerator (gen r hr k)) = gen r hr k
  rw [←eq,numerator_q]

theorem large_yes (r : ℕ) (hr : 0 < r) :
    let i := exampleCase r hr
    i.bits.length ≤ 200*r^2 ∧ Hom.answer i.A = true ∧
    2^(4*r^3) ≤ (basis i.J).length ∧
    (basis i.J).length ≤ 2^(6*i.d^3) := by
  intro i
  refine ⟨short_input hr _ (binary r hr), (homogeneous _ i.hd i.ha).1.mpr (slow r hr),?_,
    (homogeneous i.J i.hd i.ha).2.2.1.trans (homogeneous i.J i.hd i.ha).2.2.2⟩
  change 2^(4*r^3) ≤ (basis (exampleCase r hr).J).length
  rw [same]
  exact lower _ _ _ (basis_spec _).2.2

/-- Even a single marker per retained matrix costs too much. This
estimate makes no use of the chosen accuracy of integer arithmetic. -/
theorem explicit_list {c k r : ℕ} {hr : 0 < r} (h : max (c+2).size (k+1) + 10 ≤ r)
    {xs : List (Mat ℚ (r+r))}
    (cover : Covers (gen r hr) (degree (r+r)) {X | X ∈ xs})
    {x : Bits} (src : x.length ≤ 2*(exampleCase r hr).bits.length+1)
    {p : Op} {s t : Store} {n : ℕ} (run : Visit s p (init x) t n)
    (written : ∃ j, xs.length ≤ (s j).length) :
    c*((exampleCase r hr).bits.length+1)^k < n := by
  obtain ⟨j,l⟩ := written
  have start : (init x j).length ≤ x.length := by
    change (put (fun _ => []) 0 x j).length ≤ _
    by_cases e : j = 0
    · rw [e,set_here]
    rw [set_away _ (Ne.symm e)]
    exact Nat.zero_le _
  have u := (lower _ _ _ cover).trans (l.trans (run.cells j))
  have b := exceeds (large_yes r hr).1 hr h
  omega

theorem no_poly_list {p : Op} {time : Case → ℕ}
    (enc : (i : Case) → Mat ℚ i.d → Bits)
    (run : ∀ i : Case, Pass p (WG.Input.digits i.bits)
      (WG.Input.digits (vec (enc i) (basis i.J))) (time i)) :
    ¬ ∃ c k : ℕ, ∀ i, time i ≤ c*(i.bits.length+1)^k := by
  rintro ⟨c,k,h⟩
  let r := max (c+2).size (k+1) + 10
  have hr : 0 < r := by unfold r; omega
  let i := exampleCase r hr
  have a := run i []
  rw [List.append_nil,List.append_nil] at a
  have out := cells a 0
  change (WG.Input.digits (vec (enc i) (basis i.J))).length ≤
    (WG.Input.digits i.bits).length + time i at out
  rw [WG.Input.digits_len,WG.Input.digits_len] at out
  have b := exceeds (c:=c) (k:=k) (large_yes r hr).1 hr le_rfl
  have x : 2^(4*r^3) ≤ (vec (enc i) (basis i.J)).length :=
    (large_yes r hr).2.2.1.trans (vec_length_lower _ _)
  change c*(i.bits.length+1)^k + (2*i.bits.length+1) < _ at b
  specialize h i
  omega

#print axioms lower
#print axioms same
#print axioms large_yes
#print axioms explicit_list
#print axioms no_poly_list
end FastLaw.Box
