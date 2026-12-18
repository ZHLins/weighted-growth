import ModDecision
import BoxCost

namespace FastLaw.Residue
open TM (Case)

namespace Meter

variable {n : ℕ}

/-- An optional query is issued only when the index is in range and the
previous disjunction has not already succeeded. -/
def query (s : Fin (n+1) × Bool) : Option (Fin n) :=
  if h : s.1.val < n then
    if s.2 then none else some ⟨s.1.val,h⟩
  else none

/-- Charge one unit for each call to f, even if the call itself is expensive.
The counter is for the analysis only. -/
def step (f : Fin n → Bool) (z : (Fin (n+1) × Bool) × ℕ) :
    (Fin (n+1) × Bool) × ℕ :=
  let next : Fin (n+1) := if h : z.1.1.val < n then
    ⟨z.1.1.val+1,Nat.succ_lt_succ h⟩ else z.1.1
  match query z.1 with
  | none => ((next,z.1.2), z.2)
  | some j => ((next,f j), z.2+1)

theorem step_eq (f : Fin n → Bool) (z : (Fin (n+1) × Bool) × ℕ) :
    (step f z).1 = tick f z.1 := by
  rcases z with ⟨⟨i,t⟩,c⟩
  by_cases lt : i.val < n <;> cases t <;> simp [step, query, tick, lt]

def run (f : Fin n → Bool) (k : ℕ) : (Fin (n+1) × Bool) × ℕ :=
  (step f)^[k] ((0,false),0)

theorem run_eq (f : Fin n → Bool) (k : ℕ) :
    (run f k).1 = (tick f)^[k] (0,false) := by
  unfold run
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_eq, ih, Function.iterate_succ_apply']

theorem no_hit (f : Fin n → Bool) (h : scan f = false) (j : Fin n) : f j = false := by
  by_contra! ne
  have yes := (scan_iff f).mpr ⟨j,by simpa using ne⟩
  rw [h] at yes
  contradiction

/-- The stronger prefix invariant precludes a shortcut via a true accumulator. -/
theorem exhausted (f : Fin n → Bool) (h : scan f = false) (k : ℕ) (hk : k ≤ n) :
    run f k = ((⟨k,Nat.lt_succ_of_le hk⟩,false),k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have next : run f (k+1) = step f (run f k) := Function.iterate_succ_apply' ..
    rw [next, ih (by omega)]
    have lt : k < n := hk
    simp [step, query, lt, no_hit f h]

end Meter

def modulusTest (i : Case) (j : Fin (limit i - 1)) : Bool := testMod i (j.val+2)

/-- The number of outer testMod calls in the sequential verdict scan.
This counts neither the two inner scans nor the cost of any arithmetic. -/
def scanCost (i : Case) : ℕ := (Meter.run (modulusTest i) (limit i - 1)).2

theorem metered_verdict (i : Case) :
    (!(Meter.run (modulusTest i) (limit i - 1)).1.2) = verdict i := by
  rw [Meter.run_eq]
  rfl

theorem yes_scan (i : Case) (h : verdict i = true) : scan (modulusTest i) = false := by
  change (!scan (modulusTest i)) = true at h
  simpa using h

theorem scan_queries (i : Case) (h : verdict i = true) (j : Fin (limit i - 1)) :
    Meter.query (Meter.run (modulusTest i) j.val).1 = some j ∧
    testMod i (j.val+2) = false := by
  refine ⟨?_, Meter.no_hit _ (yes_scan i h) j⟩
  rw [Meter.exhausted _ (yes_scan i h) _ j.isLt.le]
  simp [Meter.query, j.isLt]

/-- The actual modulus requested at the k-th step, with k starting at zero. -/
def scannedModulus (i : Case) (k : Fin (limit i - 1)) : Option ℕ :=
  (Meter.query (Meter.run (modulusTest i) k.val).1).map (fun j => j.val+2)

theorem scan_order (i : Case) (h : verdict i = true) (k : Fin (limit i - 1)) :
    scannedModulus i k = some (k.val+2) := by
  rw [scannedModulus, (scan_queries i h k).1]
  rfl

theorem scan_once (i : Case) (h : verdict i = true) (m : ℕ) :
    (∃! k, scannedModulus i k = some m) ↔ 2 ≤ m ∧ m ≤ limit i := by
  simp only [scan_order i h, Option.some.injEq]
  constructor
  · rintro ⟨k,hk,_⟩
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨m-2,by omega⟩,by dsimp; omega,?_⟩
    intro j hj
    apply Fin.ext
    dsimp
    omega

theorem scan_exact_cost (i : Case) (h : verdict i = true) : scanCost i = limit i - 1 := by
  rw [scanCost, Meter.exhausted _ (yes_scan i h) _ le_rfl]

theorem box_scan (r : ℕ) (hr : 0 < r) :
    let i := Box.exampleCase r hr
    i.bits.length ≤ 200*r^2 ∧ verdict i = true ∧
    scanCost i = limit i - 1 ∧ 2^(4*r^3) ≤ scanCost i := by
  intro i
  have yes : verdict i = true := (decision i).2.2.trans (Box.large_yes r hr).2.1
  refine ⟨(Box.large_yes r hr).1, yes, scan_exact_cost i yes, ?_⟩
  have lo : 4*r^3 ≤ 24*i.d^3 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (show r ≤ r+r by omega) _)
  have cost : 2^(4*r^3) ≤ 2^(24*i.d^3)*(i.bits.length+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos i.bits.length))
  rw [scan_exact_cost i yes, limit]
  omega

theorem scan_exceeds {c k r : ℕ} (hr : 0 < r)
    (large : max (c+2).size (k+1) + 10 ≤ r) :
    let i := Box.exampleCase r hr
    verdict i = true ∧ c*(i.bits.length+1)^k < scanCost i := by
  intro i
  obtain ⟨sz, yes, _, lower⟩ := box_scan r hr
  have lt := Box.exceeds sz hr large
  exact ⟨yes, (Nat.le_add_right _ _).trans_lt (lt.trans_le lower)⟩

/-- Specific to this outer enumeration strategy. Even charging only one
unit per modulus on affirmative instances defeats every polynomial budget. -/
theorem no_poly_scan {time : Case → ℕ}
    (paid : ∀ i, verdict i = true → scanCost i ≤ time i) :
    ¬ ∃ c k : ℕ, ∀ i, verdict i = true → time i ≤ c*(i.bits.length+1)^k := by
  rintro ⟨c,k,bound⟩
  let r := max (c+2).size (k+1) + 10
  have hr : 0 < r := by unfold r; omega
  obtain ⟨yes,lt⟩ := scan_exceeds (c:=c) (k:=k) hr le_rfl
  exact (not_le_of_gt lt) ((paid _ yes).trans (bound _ yes))

theorem scanCost_not_polynomial :
    ¬ ∃ c k : ℕ, ∀ i, scanCost i ≤ c*(i.bits.length+1)^k := by
  rintro ⟨c,k,h⟩
  exact no_poly_scan (time:=scanCost) (fun _ _ => le_rfl) ⟨c,k,fun i _ => h i⟩

#print axioms Meter.step_eq
#print axioms Meter.run_eq
#print axioms Meter.no_hit
#print axioms Meter.exhausted
#print axioms metered_verdict
#print axioms yes_scan
#print axioms scan_queries
#print axioms scan_order
#print axioms scan_once
#print axioms scan_exact_cost
#print axioms box_scan
#print axioms scan_exceeds
#print axioms no_poly_scan
#print axioms scanCost_not_polynomial
end FastLaw.Residue
