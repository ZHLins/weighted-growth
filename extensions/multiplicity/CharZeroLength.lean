import TowerBound
import TransferLaw
import DepthCompare

namespace LawBound
open Constants
variable {K : Type} [Field K] [CharZero K] {d : ℕ} {ι : Type*} {u v : List ι}

/-- The lower bound is conditional on a single common identity for the
    entire subexponential class. It does not assume such laws always exist. -/
theorem charZero_length (hd : 2 ≤ d) (law : Common K d u v) (hne : u ≠ v) :
    2 * (∑ i ∈ orders d, i.totient * depth d i) + 4 * (d-1) ≤ u.length ∧
    u.length = v.length :=
  tower_length hd (common_rat law) hne

theorem gain (hd : 2 ≤ d) (law : Common K d u v) (hne : u ≠ v) :
    2 * (∑ i ∈ orders d, i.totient) + 4 * (d-1) + 4 * (d-2) + 12 * (d-3) ≤ u.length := by
  have a := (charZero_length hd law hne).1
  have b := depth_compare d
  omega

theorem tower2 (law : Common K 2 u v) (hne : u ≠ v) :
    8 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 2 orderCertificate2

theorem tower3 (law : Common K 3 u v) (hne : u ≠ v) :
    28 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 10 orderCertificate3

theorem tower4 (law : Common K 4 u v) (hne : u ≠ v) :
    56 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 22 orderCertificate4

theorem tower5 (law : Common K 5 u v) (hne : u ≠ v) :
    100 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 42 orderCertificate5

theorem tower6 (law : Common K 6 u v) (hne : u ≠ v) :
    216 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 98 orderCertificate6

theorem tower10 (law : Common K 10 u v) (hne : u ≠ v) :
    1400 ≤ u.length ∧ u.length = v.length :=
  by_orders (by decide) (common_rat law) hne 682 orderCertificate10

#check charZero_length
#check gain
#check tower2
#check tower3
#check tower4
#check tower5
#check tower6
#check tower10
#print axioms charZero_length
#print axioms gain
#print axioms tower2
#print axioms tower3
#print axioms tower4
#print axioms tower5
#print axioms tower6
#print axioms tower10
end LawBound
