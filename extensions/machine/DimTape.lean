import TotalC

namespace FastLaw.TM.Dim
open WG.Tape WG.Input
open WG.Gen (un joinP join_ok)

local infixr:65 " ~~ " => Op.seq

/-- Duplicate a unary packet and remove the inner delimiter. -/
def twice : Op := clone ~~ joinP

theorem twice_pass (n : ℕ) :
    Pass twice (digits (un n)) (digits (un (2*n))) (118*n + 110) := by
  have r := (clone_ok (un n)).thenDo (join_ok (un n) (un n))
  have eq : un n ++ un n = un (2*n) := by
    rw [two_mul, un, un, List.replicate_add]
  rw [eq, show (un n).length = n by simp [un]] at r
  exact r.le (by omega)

private theorem pop1 (a s : Bits) (b : Bool) :
    Runs (.pop 1) (WG.Tape.pair a (b::s)) (WG.Tape.pair a s) 1 := by
  have r := Runs.pop (WG.Tape.pair a (b::s)) 1
  rw [pair1, List.tail_cons, pair_set1] at r
  exact r

private theorem push0 (a s : Bits) (b : Bool) :
    Runs (.push 0 b) (WG.Tape.pair a s) (WG.Tape.pair (b::a) s) 1 := by
  have r := Runs.push (WG.Tape.pair a s) 0 b
  rw [pair0, pair_set0] at r
  exact r

def addBit : Op := .cond 1 (insertBit 0 true) .skip

theorem addBit_runs (n : ℕ) (b : Bool) (s t : Bits) :
    Runs addBit (WG.Tape.pair (digits (un n) ++ t) (b::s))
      (WG.Tape.pair (digits (un (WG.Bin.bit b + n)) ++ t) (b::s)) 4 := by
  cases b with
  | false =>
    rw [show WG.Bin.bit false + n = n by simp [WG.Bin.bit]]
    exact (Runs.no (i := 1) (x := insertBit 0 true) (s := WG.Tape.pair _ (false::s))
      rfl (Runs.skip _)).le (by decide)
  | true =>
    have eq : un (WG.Bin.bit true + n) = true :: un n := by
      rw [show WG.Bin.bit true + n = n+1 by simp [WG.Bin.bit, Nat.add_comm],
        un, List.replicate_succ]
      rfl
    rw [eq, digits, List.cons_append, List.cons_append]
    exact Runs.yes rfl ((push0 _ _ true).seq (push0 _ _ true))

/-- Tape 1 holds the remaining bits, most significant first. Tape 0
holds the unary accumulator immediately above the untouched suffix. -/
def body : Op := .pop 1 ~~ lift twice ~~ addBit ~~ .pop 1

theorem body_runs (n : ℕ) (b : Bool) (s t : Bits) :
    Runs body (WG.Tape.pair (digits (un n) ++ t) (true::b::s))
      (WG.Tape.pair (digits (un (WG.Bin.bit b + 2*n)) ++ t) s) (118*n + 119) := by
  have double := (twice_pass n t).shift (b::s)
  have r := (pop1 (digits (un n) ++ t) (b::s) true).seq
    (double.seq ((addBit_runs (2*n) b s t).seq (pop1 _ s b)))
  exact r.le (by omega)

/-- Composing with an arbitrary continuation lets the induction process
the high bits before the low bit. The cost telescopes in the value. -/
theorem scan_runs (x s t : Bits) {u : Store} {k : ℕ}
    (rest : Runs (.loop 1 body)
      (WG.Tape.pair (digits (un (WG.Bin.val x)) ++ t) s) u k) :
    Runs (.loop 1 body)
      (WG.Tape.pair (digits (un 0) ++ t) (spool x.reverse s)) u
      (120 * (WG.Bin.val x + x.length) + k) := by
  induction x generalizing s k with
  | nil => simpa [WG.Bin.val, spool] using rest
  | cons b x ih =>
    have next := Runs.more (i := 1) rfl (body_runs (WG.Bin.val x) b s t) rest
    have r := ih (true::b::s) next
    rw [List.reverse_cons, spool_app, List.length_cons, WG.Bin.val]
    exact r.le (by omega)

def decode : Op := flipP 0 1 ~~ .push 0 false ~~ .loop 1 body ~~ .pop 1

theorem decode_bits (x : Bits) :
    Pass decode (digits x) (digits (un (WG.Bin.val x)))
      (120 * WG.Bin.val x + 129 * x.length + 11) := by
  intro t
  have rev := flip_runs (i := 0) (j := 1) (by decide) x t (WG.Tape.pair (digits x ++ t) []) rfl
  rw [pair1, List.append_nil, pair_set0, pair_set1, pair_init] at rev
  have stop : Runs (.loop 1 body) (WG.Tape.pair (digits (un (WG.Bin.val x)) ++ t) [false])
      (WG.Tape.pair (digits (un (WG.Bin.val x)) ++ t) [false]) 1 := .stop rfl
  have loop := scan_runs x [false] t stop
  rw [spool_end, List.append_nil] at loop
  have r := rev.seq ((push0 t (digits x.reverse) false).seq (loop.seq (pop1 _ [] false)))
  rw [pair_init] at r
  exact r.le (by omega)

def time (d : ℕ) := 249*d + 11

theorem decode_pass (d : ℕ) :
    Pass decode (digits (WG.Bin.digits d)) (digits (un d)) (time d) := by
  have h := decode_bits (WG.Bin.digits d)
  rw [WG.Bin.digits_val, WG.Bin.digits_len] at h
  have size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  exact h.le (by unfold time; omega)

/-- The second packet and every subsequent bit are preserved. In the
final store all auxiliary tapes are empty, including the reversed input. -/
theorem decode_input (d : ℕ) (w : Bits) :
    Pass decode (WG.EndToEnd.inputBits d w) (WG.Dispatch.stream (un d) w) (time d) :=
  (decode_pass d).keep (digits w)

theorem decode_tail (d : ℕ) (w t : Bits) :
    Runs decode (init (WG.EndToEnd.inputBits d w ++ t))
      (init (digits (un d) ++ digits w ++ t)) (249*d + 11) :=
  decode_input d w t

#print axioms twice_pass
#print axioms addBit_runs
#print axioms body_runs
#print axioms scan_runs
#print axioms decode_bits
#print axioms decode_pass
#print axioms decode_input
#print axioms decode_tail
end FastLaw.TM.Dim
