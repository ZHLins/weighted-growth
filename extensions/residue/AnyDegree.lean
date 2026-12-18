import BoxCost
import NearQuartic

namespace FastLaw.Box

open Hom TM WG.Tape

variable {r m n : ℕ}

/-- An interpolation bound valid in every degree on the same three generators. -/
theorem any_grid (hr : 0 < r) (room : r^2 * n ≤ m) (xs : List (Mat ℚ (r+r)))
    (cover : Covers (gen r hr) m {X | X ∈ xs}) : (n+1)^(r^2) ≤ xs.length := by
  obtain ⟨p,q,g⟩ := rich r hr n
  have dim : Fintype.card (Fin r × Fin r) * n ≤ m := by
    rwa [Fintype.card_prod,Fintype.card_fin,← pow_two]
  simpa only [Fintype.card_prod,Fintype.card_fin,← pow_two] using grid_bound _ xs cover dim p q g

theorem degree_grid (hr : 0 < r) (xs : List (Mat ℚ (r+r)))
    (cover : Covers (gen r hr) m {X | X ∈ xs}) :
    (m / r^2 + 1)^(r^2) ≤ xs.length :=
  any_grid hr (Nat.mul_div_le _ _) xs cover

variable {K : Type} [Field K] [CharZero K] {ι : Type*} {u v : List ι}

/-- The length hypothesis can use either side and permits rounding down.
The alphabet of the common law need not be binary. -/
theorem common_room (hr : 0 < r) (law : Constants.Common K (r+r) u v) (hne : u ≠ v)
    (hm : u.length/2 ≤ m ∨ v.length/2 ≤ m)
    (hn : n * (2*10^18 * (Nat.log 2 r + 1)) ≤ r^2) : r^2 * n ≤ m := by
  have hd : 2 ≤ r+r := by omega
  have l := LawBound.near_quartic (n := r) hd law hne (by omega)
  have e := (LawBound.charZero_length hd law hne).2
  have p : 2 * (r^2 * n) ≤ u.length := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^18 * (Nat.log 2 r + 1))
    calc
      _ = r^2 * (n * (2*10^18 * (Nat.log 2 r + 1))) := by ring
      _ ≤ r^2 * r^2 := Nat.mul_le_mul_left _ hn
      _ = r^4 := by ring
      _ ≤ _ := l.trans_eq (by ring)
  omega

/-- Direct bound with the logarithmic loss, needing no asymptotic threshold. -/
theorem common_grid (hr : 0 < r) (law : Constants.Common K (r+r) u v) (hne : u ≠ v)
    (hm : u.length/2 ≤ m ∨ v.length/2 ≤ m)
    (xs : List (Mat ℚ (r+r))) (cover : Covers (gen r hr) m {X | X ∈ xs}) :
    (r^2 / (2*10^18 * (Nat.log 2 r + 1)) + 1)^(r^2) ≤ xs.length :=
  any_grid hr (common_room hr law hne hm (Nat.div_mul_le_self ..)) xs cover

private theorem log_scale (large : 2^67 ≤ r) : 2*10^18 * (Nat.log 2 r + 1) ≤ r := by
  have hr : 0 < r := lt_of_lt_of_le (by decide) large
  have base (j : ℕ) (h : 67 ≤ j) : 2*10^18 * (j+1) ≤ 2^j := by
    induction j, h using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  exact (base _ ((Nat.le_log_iff_pow_le (by decide) hr.ne').mpr large)).trans
    (Nat.pow_log_le_self _ hr.ne')

/-- Uniformly over all nontrivial common laws in characteristic zero.
The list being counted is a rational homogeneous covering list. -/
theorem any_degree (hr : 0 < r) (large : 2^67 ≤ r)
    (law : Constants.Common K (r+r) u v) (hne : u ≠ v)
    (hm : u.length/2 ≤ m ∨ v.length/2 ≤ m)
    (xs : List (Mat ℚ (r+r))) (cover : Covers (gen r hr) m {X | X ∈ xs}) :
    (r+1)^(r^2) ≤ xs.length := by
  apply any_grid hr _ xs cover
  apply common_room hr law hne hm
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (log_scale large)

private theorem common_exceeds {s c k : ℕ} (hs : s ≤ 200*r^2)
    (large : 2^67 ≤ r) (hc : c+1 ≤ r) (hk : 3*k+5 ≤ r) :
    c*(s+1)^k + (2*s+1) < (r+1)^(r^2) := by
  have h200 : 200 ≤ r := le_trans (by decide) large
  have size : s+1 ≤ (r+1)^3 := by
    have lower := Nat.mul_le_mul_right (r^2) h200
    nlinarith
  have bound : 1+3*(k+1) < r^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r
    omega
  calc
    _ ≤ (c+2)*(s+1)^(k+1) := by
      have p : c*(s+1)^k ≤ c*(s+1)^(k+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_succ _))
      have q : s+1 ≤ (s+1)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      rw [Nat.add_mul c 2]
      omega
    _ ≤ (r+1)*((r+1)^3)^(k+1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left size _)
    _ = (r+1)^(1+3*(k+1)) := by rw [pow_add (r+1) 1,pow_one,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by omega) bound

/-- This consequence assumes an explicit stack storing at least one
marker per member of a homogeneous cover. It imposes no such requirement
on arbitrary decision procedures. -/
theorem any_degree_visit {c k : ℕ} {hr : 0 < r} (large : 2^67 ≤ r)
    (hc : c+1 ≤ r) (hk : 3*k+5 ≤ r)
    (law : Constants.Common K (r+r) u v) (hne : u ≠ v)
    (hm : u.length/2 ≤ m ∨ v.length/2 ≤ m)
    {xs : List (Mat ℚ (r+r))} (cover : Covers (gen r hr) m {X | X ∈ xs})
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
  have upper := (any_degree hr large law hne hm xs cover).trans (l.trans (run.cells j))
  have lower := common_exceeds (large_yes r hr).1 large hc hk
  omega

#print axioms any_degree_visit
#print axioms any_grid
#print axioms degree_grid
#print axioms common_room
#print axioms common_grid
#print axioms any_degree

end FastLaw.Box
