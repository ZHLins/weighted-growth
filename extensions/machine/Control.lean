import Cost
import Device
import DimTape

namespace FastLaw.TM
open WG.Tape WG.Input
open WG.Gen (un duo sealP seal_ok joinP join_ok)

/-- The index records the mathematical instance only. The program
receives Case.bits, with no length, clock or auxiliary data. -/
structure Case where
  d : ℕ
  a : ℕ
  hd : 0 < d
  ha : 0 < a
  A : Fin a → Hom.Mat ℚ d

namespace Case

def body (i : Case) : Bits := WG.MachineC.input i.A
def bits (i : Case) : Bits := WG.EndToEnd.inputBits i.d i.body
def unary (i : Case) : Bits := duo (un i.d) i.body
def out (i : Case) : Bits := [Hom.answer i.A]
def credit (i : Case) : ℕ := 2^(i.d^3)*(i.bits.length+1)

theorem exp_le (i : Case) : 2^(i.d^3) ≤ i.credit :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem length_le (i : Case) : i.bits.length+1 ≤ i.credit :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem small_exp (c : ℕ) : Small credit (fun i => 2^(c*i.d^3)) := by
  apply ((Small.self credit).pow c).mono
  intro i
  rw [mul_comm c, pow_mul]
  exact Nat.pow_le_pow_left (exp_le i) c

theorem le_cube (i : Case) : i.d ≤ i.d^3 := by
  simpa using Nat.pow_le_pow_right i.hd (show 1 ≤ 3 by decide)

theorem small_d : Small credit d :=
  (Small.self credit).mono fun i =>
    (le_cube i).trans (Nat.lt_two_pow_self.le.trans (exp_le i))

theorem fits_bits : Fits credit bits :=
  (Small.self credit).mono fun i => (Nat.le_succ _).trans (length_le i)

theorem fits_body : Fits credit body := by
  apply Small.mono fits_bits
  intro i
  rw [bits, WG.EndToEnd.input_length]
  omega

theorem fits_unary : Fits credit unary := small_d.unary.duo fits_body

theorem small_a : Small credit a :=
  Small.mono fits_bits fun i => (canonical_bits i.A).1

theorem small_N : Small credit (fun i => N i.d) :=
  (small_exp 6).mono fun i => N_tight i.d i.hd

theorem small_L : Small credit (fun i => L i.d) := by
  apply (small_exp 6).mono
  intro i
  have := le_cube i
  exact (L_tight i.d i.hd).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem small_B : Small credit (fun i => B i.d) := by
  apply (small_exp 4).mono
  intro i
  exact (B_upper i.d).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 (le_cube i)))

theorem small_budget (c k : ℕ) :
    Small credit (fun i => budget c k i.d i.bits.length) :=
  (small_exp c).mul (((Small.self credit).mono length_le).pow k)

theorem small_width : Small credit (fun i => 2^(40*i.d^3)*(i.bits.length+1)) :=
  (small_exp 40).mul ((Small.self credit).mono length_le)

theorem decode_raw : Raw credit bits unary :=
  ⟨Dim.decode, _, ((Small.num credit 249).mul small_d).add (Small.num credit 11),
    fun i => Dim.decode_input i.d i.body⟩

local infixr:65 " ~~ " => Op.seq

/-- Each packet can be wrapped separately. The final join puts a
single outer frame around both without reading any subsequent bit. -/
def frameTwo : Op := sealP ~~ dip sealP ~~ joinP

theorem frameTwo_pass (u v : Bits) :
    Pass frameTwo (duo u v) (digits (duo u v)) (100*((duo u v).length+1)) := by
  have p := (seal_ok u).keep (digits v)
  have q := (seal_ok v).dipWord (digits u)
  apply (p.thenDo (q.thenDo (join_ok (digits u) (digits v)))).le
  simp only [duo, List.length_append, digits_len]
  omega

private def restore (b : Bool) : Op := .pop 0 ~~ .pop 0 ~~ .push 0 b

private theorem restore_runs (b : Bool) (t : Bits) :
    Runs (restore b) (init (b::false::t)) (init (b::t)) 5 := by
  have p := Runs.push (WG.Tape.pair t []) 0 b
  rw [pair0, pair_set0] at p
  rw [← pair_init, ← pair_init (b::t)]
  exact (eat_runs ..).seq ((eat_runs ..).seq p)

def emit : Op := .pop 0 ~~ .cond 0 (restore true) (restore false)

theorem emit_pass (b : Bool) : Pass emit (digits [b]) [b] 8 := by
  intro t
  have pop := eat_runs true (b::false::t) []
  rw [pair_init, pair_init] at pop
  cases b
  · exact pop.seq (.no rfl (restore_runs false t))
  · exact pop.seq (.yes rfl (restore_runs true t))

theorem emit_raw : Raw credit (fun i => digits i.out) out :=
  ⟨emit, _, Small.num credit 8, fun _ => emit_pass _⟩

theorem wrap_bits : Raw credit bits (fun i => digits i.bits) :=
  ⟨frameTwo, _, (Small.num credit 100).mul (Small.add fits_bits (Small.num credit 1)),
    fun i => frameTwo_pass (WG.Bin.digits i.d) i.body⟩

theorem wrap_unary : Raw credit unary (fun i => digits i.unary) :=
  ⟨frameTwo, _, (Small.num credit 100).mul (Small.add fits_unary (Small.num credit 1)),
    fun i => frameTwo_pass (un i.d) i.body⟩

theorem raw_of_bits (h : F credit bits out) : Raw credit bits out :=
  wrap_bits.trans (h.2.trans emit_raw)

theorem raw_of_unary (h : F credit unary out) : Raw credit bits out :=
  decode_raw.trans (wrap_unary.trans (h.2.trans emit_raw))

/-- This estimate separates the dimension parameter and input length.
The exponent k is independent of both. -/
theorem credit_power (i : Case) (k : ℕ) :
    (i.credit+2)^k ≤ budget (2*k) (k+1) i.d i.bits.length := by
  have two : 2 ≤ i.credit := by
    apply le_trans _ (exp_le i)
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (pow_pos i.hd 3)
  have up : i.credit + 2 ≤ 2^(2*i.d^3) * (i.bits.length+1) := by
    apply le_trans (show i.credit + 2 ≤ 2*i.credit by omega)
    simpa [credit, budget] using multi_budget 1 1 i.d i.bits.length i.hd
  apply (Nat.pow_le_pow_left up k).trans
  rw [mul_pow, ← pow_mul, show 2*i.d^3*k = 2*k*i.d^3 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem matrix_runs_of_pass (p : Op) (t : Case → ℕ) (k : ℕ)
    (ht : ∀ i, t i ≤ (i.credit+2)^k) (h : ∀ i, Pass p i.bits i.out (t i)) :
    MatrixRuns p (2*k) (k+1) := by
  intro d a A hd ha u
  let i : Case := ⟨d, a, hd, ha, A⟩
  refine ⟨t i, (ht i).trans (credit_power i k), ?_⟩
  change Runs p (init i.bits) (init i.out) (t i)
  simpa only [List.append_nil] using h i []

theorem compile_raw (h : Raw credit bits out) :
    ∃ p c k, 1 ≤ k ∧ MatrixRuns p c k ∧ MatrixDevices p c k := by
  obtain ⟨p, t, ⟨k, ht⟩, r⟩ := h
  have runs := matrix_runs_of_pass p t k ht r
  exact ⟨p, 2*k, k+1, Nat.succ_pos _, runs, matrix_devices p _ _ (Nat.succ_pos _) runs⟩

theorem compile_bits (h : F credit bits out) :
    ∃ p c k, 1 ≤ k ∧ MatrixRuns p c k ∧ MatrixDevices p c k :=
  compile_raw (raw_of_bits h)

theorem compile_unary (h : F credit unary out) :
    ∃ p c k, 1 ≤ k ∧ MatrixRuns p c k ∧ MatrixDevices p c k :=
  compile_raw (raw_of_unary h)

#print axioms small_d
#print axioms small_a
#print axioms fits_bits
#print axioms fits_body
#print axioms fits_unary
#print axioms small_exp
#print axioms small_N
#print axioms small_L
#print axioms small_B
#print axioms small_budget
#print axioms small_width
#print axioms decode_raw
#print axioms frameTwo_pass
#print axioms emit_pass
#print axioms raw_of_bits
#print axioms raw_of_unary
#print axioms credit_power
#print axioms matrix_runs_of_pass
#print axioms compile_raw
#print axioms compile_bits
#print axioms compile_unary
end Case
end FastLaw.TM
