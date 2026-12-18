import FastC

namespace FastLaw.Setup

/-- Euclidean division with a fixed iteration budget. After termination
the remaining iterations leave both registers unchanged. The first
argument is always at most twice the dimension in the setup algorithm. -/
def remainderStep (r : ℕ × ℕ) (_ : ℕ) : ℕ × ℕ :=
  if r.1 = 0 then r else (r.2 % r.1, r.1)

def remainderRun (x y n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl remainderStep (x,y)

def smallGcd (x y : ℕ) : ℕ := (remainderRun x y x).2

def smallLcm (x y : ℕ) : ℕ := x*y / smallGcd x y

theorem remainder_spec (x y n : ℕ) :
    let r := remainderRun x y n
    r.1 ≤ x-n ∧ r.2 ≤ max x y ∧ r.1.gcd r.2 = x.gcd y := by
  induction n with
  | zero => simp [remainderRun]
  | succ n ih =>
    have step : remainderRun x y (n+1) = remainderStep (remainderRun x y n) n := by
      simp [remainderRun, List.range_succ]
    obtain ⟨first, second, same⟩ := ih
    dsimp only
    rw [step, remainderStep]
    split
    · exact ⟨by omega, second, same⟩
    · have smaller := Nat.mod_lt (remainderRun x y n).2 (show 0 < (remainderRun x y n).1 by omega)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [Nat.gcd_rec] at same
        exact same

theorem smallGcd_eq (x y : ℕ) : smallGcd x y = Nat.gcd x y := by
  obtain ⟨first, _, same⟩ := remainder_spec x y x
  have zero : (remainderRun x y x).1 = 0 := by omega
  rw [zero, Nat.gcd_zero_left] at same
  exact same

theorem smallLcm_eq (x y : ℕ) : smallLcm x y = Nat.lcm x y := by
  rw [smallLcm, smallGcd_eq]
  rfl

/-- The two accumulators count successful tests and calls to gcd. -/
def phiStep (j : ℕ) (acc : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (if smallGcd j i = 1 then acc.1 + 1 else acc.1, acc.2 + 1)

def phiRun (j n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl (phiStep j) (0, 0)

theorem phiRun_spec (j n : ℕ) :
    (phiRun j n).1 = ((Finset.range n).filter (Nat.Coprime j)).card ∧
    (phiRun j n).2 = n := by
  induction n with
  | zero => simp [phiRun]
  | succ n ih =>
    have step : phiRun j (n+1) = phiStep j (phiRun j n) n := by
      simp [phiRun, List.range_succ]
    have out : n ∉ (Finset.range n).filter (Nat.Coprime j) := by simp
    rw [step, Finset.range_add_one, Finset.filter_insert]
    by_cases h : j.Coprime n
    · rw [ite_eq_left h, Finset.card_insert_of_notMem out]
      simp only [phiStep, smallGcd_eq, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mp h), ih.1, ih.2, and_self]
    · rw [ite_eq_right h]
      have hn : j.gcd n ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr h
      simp only [phiStep, smallGcd_eq, ite_eq_right hn, ih.1, ih.2, and_self]

theorem phiRun_bound (j n : ℕ) :
    (phiRun j n).1 ≤ n ∧ (phiRun j n).2 = n := by
  obtain ⟨a, b⟩ := phiRun_spec j n
  rw [a]
  exact ⟨(Finset.card_filter_le _ _).trans_eq (Finset.card_range n), b⟩

theorem phiRun_eq (j : ℕ) : phiRun j j = (j.totient, j) :=
  Prod.ext (phiRun_spec j j).1 (phiRun_spec j j).2

/-- Calls in the totient loop and in the lcm update are counted separately. -/
structure State where
  value : ℕ
  gcdCalls : ℕ
  lcmCalls : ℕ
  remainderRounds : ℕ

def step (d : ℕ) (acc : State) (i : ℕ) : State :=
  let j := i+1
  let p := phiRun j j
  let calls := acc.gcdCalls + p.2
  let rounds := acc.remainderRounds + p.2 * j
  if p.1 ≤ d then ⟨smallLcm j acc.value, calls, acc.lcmCalls + 1, rounds + j⟩
  else ⟨acc.value, calls, acc.lcmCalls, rounds⟩

def run (d n : ℕ) : State :=
  (List.range n).foldl (step d) ⟨1, 0, 0, 0⟩

def setup (d : ℕ) : State := run d (2*d)

theorem run_succ (d n : ℕ) : run d (n+1) = step d (run d n) n := by
  simp [run, List.range_succ]

theorem run_spec (d n : ℕ) :
    let accepted := (Finset.Icc 1 n).filter (fun j => j.totient ≤ d)
    (run d n).value = accepted.lcm id ∧
    2 * (run d n).gcdCalls = n * (n+1) ∧ (run d n).lcmCalls = accepted.card := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨val, gcd, lcm⟩ := ih
    have inc : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have out : n+1 ∉ (Finset.Icc 1 n).filter (fun j => j.totient ≤ d) := by simp
    have count : 2 * ((run d n).gcdCalls + (n+1)) = (n+1) * (n+1+1) := by
      rw [mul_add, gcd]
      ring
    dsimp only
    rw [run_succ, inc, Finset.filter_insert]
    simp only [step, phiRun_eq, smallLcm_eq]
    split
    · rw [Finset.lcm_insert, Finset.card_insert_of_notMem out]
      exact ⟨congrArg (Nat.lcm (n+1)) val, count, congrArg Nat.succ lcm⟩
    · exact ⟨val, count, lcm⟩

theorem run_bound (d n : ℕ) :
    (run d n).value ∣ B d ∧ 0 < (run d n).value ∧ (run d n).value ≤ B d ∧
      (run d n).lcmCalls ≤ n := by
  have dv : (run d n).value ∣ B d := by
    rw [(run_spec d n).1]
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨mem, ht⟩ := Finset.mem_filter.mp hj
    exact B_dvd (Finset.mem_Icc.mp mem).1 ht
  refine ⟨dv, Nat.pos_of_dvd_of_pos dv (Bpos d), Nat.le_of_dvd (Bpos d) dv, ?_⟩
  rw [(run_spec d n).2.2]
  apply (Finset.card_filter_le _ _).trans
  simp

theorem setup_spec (d : ℕ) :
    (setup d).value = B d ∧ (setup d).gcdCalls = 2*d^2+d ∧ (setup d).lcmCalls ≤ 2*d := by
  refine ⟨(run_spec d (2*d)).1, ?_, (run_bound d (2*d)).2.2.2⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [setup, (run_spec d (2*d)).2.1]
  ring

/-- Each lcm can itself use a single gcd, one product and an exact division. -/
theorem calls (d : ℕ) :
    (setup d).gcdCalls + (setup d).lcmCalls ≤ 2*d^2 + 3*d := by
  obtain ⟨_, g, l⟩ := setup_spec d
  omega

/-- Every call from the iteration for j has precisely j register steps,
including the identity steps after the first register is zero. -/
theorem rounds_bound (d n : ℕ) :
    (run d n).remainderRounds ≤ n * ((run d n).gcdCalls + (run d n).lcmCalls) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run_succ]
    simp only [step, phiRun_eq]
    split <;> dsimp only <;> nlinarith

theorem rounds (d : ℕ) : (setup d).remainderRounds ≤ 4*d^3 + 6*d^2 := by
  apply (rounds_bound d (2*d)).trans
  exact (Nat.mul_le_mul_left (2*d) (calls d)).trans_eq (by ring)

/-- Size of both registers in any inner loop, covering gcd(j,i)
and gcd(j,current lcm) with the same estimate. -/
theorem register_width {d j y : ℕ} (hj : j ≤ 2*d) (hy : y ≤ 2^(4*d)) (n : ℕ) :
    (remainderRun j y n).1.size ≤ 4*d + 1 ∧ (remainderRun j y n).2.size ≤ 4*d + 1 := by
  have a : j ≤ 2^(4*d) := (show j ≤ 4*d by omega).trans Nat.lt_two_pow_self.le
  obtain ⟨left, right, _⟩ := remainder_spec j y n
  exact ⟨WG.Height.magnitudeBits (left.trans ((Nat.sub_le _ _).trans a)),
    WG.Height.magnitudeBits (right.trans (max_le a hy))⟩

theorem update_width (d i : ℕ) (hi : i < 2*d) :
    let z := (run d i).value
    let j := i+1
    let g := smallGcd j z
    0 < g ∧ g ∣ j*z ∧ g * smallLcm j z = j*z ∧
    (j*z).size ≤ 6*d + 1 ∧ (j.totient ≤ d → smallLcm j z ≤ B d) := by
  intro z j g
  have hj : 0 < j := Nat.succ_pos i
  have hz : z ≤ 2^(4*d) := (run_bound d i).2.2.1.trans (B_upper d)
  have bound : j ≤ 2^(2*d) := Nat.le_trans hi Nat.lt_two_pow_self.le
  have exactness : g * smallLcm j z = j*z := by
    unfold g
    rw [smallGcd_eq, smallLcm_eq, Nat.gcd_mul_lcm]
  refine ⟨?_, ⟨_,exactness.symm⟩, exactness, ?_, ?_⟩
  · unfold g
    rw [smallGcd_eq]
    exact Nat.gcd_pos_of_pos_left _ hj
  · apply WG.Height.magnitudeBits
    apply (Nat.mul_le_mul bound hz).trans
    rw [← pow_add, show 2*d+4*d = 6*d by omega]
  · intro ht
    rw [smallLcm_eq]
    exact Nat.le_of_dvd (Bpos d) (Nat.lcm_dvd (B_dvd hj ht) (run_bound d i).1)

theorem state_width (d n : ℕ) (hn : n ≤ 2*d) :
    let r := run d n
    r.value.size ≤ 4*d + 1 ∧ r.gcdCalls.size ≤ 4*d + 1 ∧
    r.lcmCalls.size ≤ 4*d + 1 ∧ r.remainderRounds.size ≤ 6*d + 1 := by
  intro r
  have sq : (n+1)^2 ≤ 2^(4*d) := by
    have a : n+1 ≤ 2^(2*d) := lt_of_le_of_lt hn Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left a 2).trans
    rw [← pow_mul, show 2*d*2 = 4*d by omega]
  have count : r.gcdCalls + r.lcmCalls ≤ 2^(4*d) := by
    apply le_trans _ sq
    unfold r
    nlinarith [(run_spec d n).2.1, (run_bound d n).2.2.2]
  refine ⟨WG.Height.magnitudeBits ((run_bound d n).2.2.1.trans (B_upper d)),
    WG.Height.magnitudeBits (by omega), WG.Height.magnitudeBits (by omega), ?_⟩
  apply WG.Height.magnitudeBits
  apply (rounds_bound d n).trans
  apply (Nat.mul_le_mul (hn.trans Nat.lt_two_pow_self.le) count).trans
  rw [← pow_add, show 2*d+4*d = 6*d by omega]

#print axioms remainder_spec
#print axioms smallGcd_eq
#print axioms smallLcm_eq
#print axioms phiRun_spec
#print axioms phiRun_bound
#print axioms phiRun_eq
#print axioms run_succ
#print axioms run_spec
#print axioms run_bound
#print axioms setup_spec
#print axioms calls
#print axioms rounds_bound
#print axioms rounds
#print axioms register_width
#print axioms update_width
#print axioms state_width
end FastLaw.Setup
