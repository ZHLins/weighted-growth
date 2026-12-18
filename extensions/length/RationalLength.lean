import AllOrders
import ShiftLaw
import RunPolynomialTail
import RunPolynomialCertificates

/- All words use the same predicate as the real-dimension obstruction.
   The alphabet and its universe are arbitrary. No minimality, balance
   or nonemptiness hypothesis is needed. -/
namespace LawBound
open Constants
variable {ι : Type*} {d : ℕ} {u v : List ι}

theorem selected_orders (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (T : Finset ℕ) (ok : ∀ t ∈ T, allowed d t) :
    2 * (∑ t ∈ T, t.totient) + 4 * (d-1) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨x,y,h,k,hx,hy⟩ := distinct_binary law hne
  obtain ⟨S,hS,card⟩ := cyclotomic_count (d:=d) T ok
  have nz (z : ℂ) (hz : z ∈ S) : z ≠ 0 := by
    obtain ⟨a,b,ha,hb,_,rfl⟩ := hS z hz
    exact mul_ne_zero ha.isUnit.ne_zero hb.isUnit.ne_zero
  rw [hx,hy,← card]
  exact length_bound_sharp hd h k S nz
    (fun a b hab z hz => all_values (by omega) a b hab z (hS z hz))
    (fun _ _ hab => initial_equal hd hab)

/-- Each side of a nontrivial common law for the rational subexponential
    class has length at least twice the number of tested roots, plus
    four times the dimension of the nilpotent shift. -/
theorem rational_length (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v) :
    2 * (∑ t ∈ orders d, t.totient) + 4 * (d-1) ≤ u.length ∧ u.length = v.length :=
  selected_orders hd law hne (orders d) (fun _ ht => mem_orders.mp ht)

theorem from_certificate (hd : 2 ≤ d) (law : Common ℚ d u v) (hne : u ≠ v)
    (N : ℕ) (cert : ∃ T : Finset ℕ, (∀ t ∈ T, allowed d t) ∧ N ≤ ∑ t ∈ T, t.totient) :
    2 * N + 4 * (d-1) ≤ u.length ∧ u.length = v.length := by
  obtain ⟨T,hT,hN⟩ := cert
  have b := selected_orders hd law hne T hT
  omega

theorem certificate2 :
    ∃ T : Finset ℕ, (∀ t ∈ T, allowed 2 t) ∧ 2 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1,2},?_,by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact ⟨1,1,by decide +kernel⟩
  · exact ⟨2,1,by decide +kernel⟩

theorem length2 (law : Common ℚ 2 u v) (hne : u ≠ v) :
    8 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 2 certificate2

theorem length3 (law : Common ℚ 3 u v) (hne : u ≠ v) :
    24 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 8 certificate3

theorem length4 (law : Common ℚ 4 u v) (hne : u ≠ v) :
    36 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 12 certificate4

theorem length5 (law : Common ℚ 5 u v) (hne : u ≠ v) :
    64 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 24 certificate5

theorem length6 (law : Common ℚ 6 u v) (hne : u ≠ v) :
    132 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 56 certificate6

theorem length10 (law : Common ℚ 10 u v) (hne : u ≠ v) :
    740 ≤ u.length ∧ u.length = v.length :=
  from_certificate (by decide) law hne 352 certificate10

#check rational_length
#check length10
#print axioms selected_orders
#print axioms rational_length
#print axioms from_certificate
#print axioms certificate2
#print axioms length2
#print axioms length3
#print axioms length4
#print axioms length5
#print axioms length6
#print axioms length10
end LawBound
