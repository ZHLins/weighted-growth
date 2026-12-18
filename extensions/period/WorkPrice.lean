import TraceC
import TableBounds
import WordCost
import GramInputs

namespace FastLaw.Hom
open WG.Height
variable {a d s : ℕ}

/-- Every grid the selection algorithm actually visits, including grids
whose last column is dependent. -/
theorem every_table (A : Fin a → Mat ℚ d) (hd : 0 < d) (hb : ∀ i, InputBits (A i) s) :
    ∀ q ∈ requests A, Bareiss.SafeTable A s (degree d) q.1.get q.2 := by
  intro q hq
  obtain ⟨hk,ind,hf,hx⟩ := (requests_spec A).2 q hq
  exact Bareiss.safe_table A q.1.get q.2 hd hb (hk.trans (cap_le d)) (degree_bound d) hf hx ind

/-- A full evaluation of the two words on each retained pair may use
integer arithmetic on representatives. -/
theorem every_pair (A : Fin a → Mat ℚ d) (hd : 0 < d) (hb : ∀ i, InputBits (A i) s) :
    ∀ x ∈ basis A, ∀ y ∈ basis A, ∃ u v : List (Fin a),
      u ≠ [] ∧ v ≠ [] ∧ u.length ≤ N d ∧ v.length ≤ N d ∧
      (u.map A).prod = x ∧ (v.map A).prod = y ∧
      (integerPairTest A u v = true ↔ wordValue (pair d).1 x y = wordValue (pair d).2 x y) ∧
      evalSafe A u v (2^(24*d^3)*(s+1)) := by
  intro x hx y hy
  exact basis_integer_test A hd hb ((representatives A).2.2 x hx) ((representatives A).2.2 y hy)

theorem every_input (A : Fin a → Mat ℚ d) (hd : 0 < d) (hb : ∀ i, InputBits (A i) s) :
    ∀ q ∈ requests A, ∀ i j, ∀ T : Finset (Slot d), ∀ e ≤ degree d,
      let X := Bareiss.extend q.1.get q.2 i
      let Y := Bareiss.extend q.1.get q.2 j
      ((∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2)^e).natAbs
        ≤ 2^(2^(33*d^3)*(s+1)) := by
  intro q hq i j T e he
  have all := (every_table A hd hb q hq).1
  exact gram_partial_power A hd hb _ _ (all i) (all j) T e (he.trans (degree_bound d))

/-- Charges for the input, preprocessing, the queue, initial Gram cells,
the full grids of eliminations and all ordered pairs. Strictly a cost
model for the algebraic algorithm. -/
def instructions (A : Fin a → Mat ℚ d) (s : ℕ) : ℕ :=
  16 * ((s+1) + (d+1)^5 + (L d+1) +
        (requests A).length * ((d+1)^3 + 1) +
        total A initialization * ((d+1)^2 + (degree d+1)) +
        total A work +
        (basis A).length^2 * ((N d+1) + (L d+1)) * (d+1)^3)

def width (d s : ℕ) := 2^(40*d^3)*(s+1)
def bitCharge (A : Fin a → Mat ℚ d) (s : ℕ) :=
  instructions A s * (width d s)^3

theorem scale (hd : 0 < d) :
    let t := 2^(7*d^3)
    N d+1 ≤ t ∧ d+1 ≤ t ∧ L d+1 ≤ t ∧ degree d+1 ≤ t ∧ 1 ≤ t := by
  intro t
  have n := N_succ_height d hd
  have h : d ≤ d^3 := Nat.le_self_pow (by decide) d
  have hL : L d + 1 ≤ t := Nat.succ_le_of_lt <|
    lt_of_le_of_lt (L_tight d hd) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hD : d+1 ≤ t := Nat.succ_le_of_lt <|
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨n,hD,hL,(Nat.succ_le_succ (degree_bound d)).trans hL,Nat.succ_le_of_lt (by omega)⟩

private theorem sum_control {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) :
    16 * (b + t^5 + t + t*b*(t^3+1) + t^3*b*(t^2+t) +
      t^4*b + t^2*(t+t)*t^3) ≤ 2^8*t^6*b := by
  have h (j : ℕ) (hj : j ≤ 6) : t^j*b ≤ t^6*b :=
    Nat.mul_le_mul_right b (Nat.pow_le_pow_right ht hj)
  have g (j : ℕ) (hj : j ≤ 6) : t^j ≤ t^6*b :=
    (Nat.pow_le_pow_right ht hj).trans (Nat.le_mul_of_pos_right _ hb)
  have b0 : b ≤ t^6*b := Nat.le_mul_of_pos_left _ (pow_pos ht _)
  linarith only [h 1 (by decide),h 4 (by decide),h 5 (by decide),
    g 1 (by decide),g 5 (by decide),g 6 (by decide),b0]

theorem budget (A : Fin a → Mat ℚ d) (hd : 0 < d) (ha : a ≤ s) :
    instructions A s ≤ 2^(50*d^3)*(s+1) := by
  let t := 2^(7*d^3)
  obtain ⟨n,z,l,m,ht⟩ := scale hd
  have b := ha.trans (Nat.le_succ s)
  have q : (requests A).length ≤ t*(s+1) := (requests_spec A).1.trans
    (Nat.mul_le_mul ((Nat.succ_le_succ (cap_le d)).trans n) b)
  have init : total A initialization ≤ t^3*(s+1) := (table_work A).1.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left n 3) b)
  have updates : total A work ≤ t^4*(s+1) := (table_work A).2.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left n 4) b)
  have bas : (basis A).length ≤ t :=
    ((representatives A).1.trans (cap_le d)).trans ((Nat.le_succ _).trans n)
  have bound := sum_control ht (Nat.succ_pos s)
  refine le_trans ?_ (bound.trans ?_)
  · unfold instructions
    gcongr
  · apply Nat.mul_le_mul_right
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := pow_pos hd 3; omega)

theorem bit_bound (A : Fin a → Mat ℚ d) (hd : 0 < d) (ha : a ≤ s) :
    bitCharge A s ≤ 2^(170*d^3)*(s+1)^4 := by
  unfold bitCharge width
  apply (Nat.mul_le_mul_right _ (budget A hd ha)).trans
  rw [mul_pow,← pow_mul,show 170*d^3 = 50*d^3 + 40*d^3*3 by ring,pow_add]
  exact le_of_eq (by ring)

#print axioms every_table
#print axioms every_pair
#print axioms every_input
#print axioms budget
#print axioms bit_bound
end FastLaw.Hom
