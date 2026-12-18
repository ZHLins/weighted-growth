import RationalLength
import MultipleRoots
import JordanRead
import JordanSlow
import PrimeProducts

namespace LawBound
open Constants Polynomial
variable {ι : Type*} {d : ℕ} {u v : List ι}

theorem signs (hd : 2 ≤ d) (x y : List Bool) (law : Common ℚ d x y)
    (c : ℂ) (hc : c = 1 ∨ c = -1) :
    (X - C c) ^ (d - 1) ∣ runs x - runs y := by
  have h (q : ℚ) (hq : q = 1 ∨ q = -1) :
      (X - C (q:ℂ)) ^ (d - 1) ∣ runs x - runs y := by
    have h' : Common ℚ (d-1+1) x y := by rwa [Nat.sub_add_cancel (by omega)]
    exact jordan_dvd (jordan_law (by omega : 0 < d-1) h' q hq)
  rcases hc with rfl|rfl
  · simpa using h 1 (Or.inl rfl)
  · simpa using h (-1) (Or.inr rfl)

theorem selected_full (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (T : Finset ℕ) (ok : ∀ t ∈ T, allowed d t) :
    2 * (∑ t ∈ T, t.totient) + 4 * (d-1) + 4 * (d-2) ≤ u.length ∧ u.length = v.length := by
  classical
  obtain ⟨x,y,h,k,hx,hy⟩ := distinct_binary law hne
  obtain ⟨S,hS,card⟩ := cyclotomic_count (d:=d) T ok
  let R := insert (1:ℂ) (insert (-1) S)
  have more : S.card ≤ R.card := Finset.card_le_card (by
    intro z hz
    simp [R,hz])
  have nz (z : ℂ) (hz : z ∈ R) : z ≠ 0 := by
    simp only [R,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|hs
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
    · obtain ⟨a,b,ha,hb,_,rfl⟩ := hS z hs
      exact mul_ne_zero ha.isUnit.ne_zero hb.isUnit.ne_zero
  have ev (a b : List Bool) (hab : Common ℚ d a b) (z : ℂ) (hz : z ∈ R) :
      (runs a).eval z = (runs b).eval z := by
    by_cases hs : z ∈ S
    · exact all_values (by omega) a b hab z (hS z hs)
    have hc : z = 1 ∨ z = -1 := by simpa [R,hs] using hz
    have dv := (dvd_pow_self _ (by omega : d-1 ≠ 0)).trans (signs hd a b hab z hc)
    have van : (runs a - runs b).eval z = 0 := dvd_iff_isRoot.mp dv
    rwa [eval_sub,sub_eq_zero] at van
  have bound := length_bound_multiple hd h k R nz ev (fun _ _ e => initial_equal hd e)
    (by simp [R]) (by simp [R]) (signs hd)
  omega

/-- The full finite lower bound. It applies to an arbitrary alphabet and
    to the same class of semigroups as the rational law of Theorem C. -/
theorem rational_length_full (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v) :
    2 * (∑ t ∈ orders d, t.totient) + 4 * (d-1) + 4 * (d-2) ≤ u.length ∧
    u.length = v.length :=
  selected_full hd law hne (orders d) (fun _ ht => mem_orders.mp ht)

theorem prime_length (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    {k : ℕ} (hk : 3*k ≤ d) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ k < p ∧ p ≤ 2*k) :
    2 * ((∑ p ∈ P, (p-1)) * ∑ m ∈ Finset.Icc 1 k, m.totient) +
      4 * (d-1) + 4 * (d-2) ≤ u.length := by
  have h := (rational_length_full hd law hne).1
  have le := prime_products hk P hp
  omega

theorem certified_full (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (N : ℕ) (cert : ∃ T : Finset ℕ, (∀ t ∈ T, allowed d t) ∧ N ≤ ∑ t ∈ T, t.totient) :
    2 * N + 4 * (d-1) + 4 * (d-2) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨T,hT,hN⟩ := cert
  have b := selected_full hd law hne T hT
  omega

theorem full2 (law : Common ℚ 2 u v) (hne : u ≠ v) :
    8 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 2 certificate2

theorem full3 (law : Common ℚ 3 u v) (hne : u ≠ v) :
    28 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 8 certificate3

theorem full4 (law : Common ℚ 4 u v) (hne : u ≠ v) :
    44 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 12 certificate4

theorem full5 (law : Common ℚ 5 u v) (hne : u ≠ v) :
    76 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 24 certificate5

theorem full6 (law : Common ℚ 6 u v) (hne : u ≠ v) :
    148 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 56 certificate6

theorem full10 (law : Common ℚ 10 u v) (hne : u ≠ v) :
    772 ≤ u.length ∧ u.length = v.length :=
  certified_full (by decide) law hne 352 certificate10

#check rational_length_full
#check prime_length
#check full2
#check full3
#check full4
#check full5
#check full6
#check full10
#print axioms signs
#print axioms selected_full
#print axioms rational_length_full
#print axioms prime_length
#print axioms certified_full
#print axioms full2
#print axioms full3
#print axioms full4
#print axioms full5
#print axioms full6
#print axioms full10
end LawBound
