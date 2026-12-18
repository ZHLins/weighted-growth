import AddTape

namespace FastLaw.TM.Sub

open WG.Tape WG.Input
open WG.Bin (val bit digit carry)
local infixr:65 " ~~ " => Op.seq

/-- Add the complemented second operand with initial carry one. A final
carry means that the difference is nonnegative. -/
def rule : Add.Rule := fun a b c => (digit a (!b) c, carry a (!b) c)
def diff (x y : Bits) := Add.out rule false true x y
def ok (x y : Bits) := Add.flag rule true x y
def residue (x y : Bits) := if ok x y then diff x y else x

theorem diff_length (x y : Bits) : (diff x y).length = x.length :=
  Add.out_length rule false true x y

theorem residue_length (x y : Bits) : (residue x y).length = x.length := by
  unfold residue
  split
  · exact diff_length x y
  · rfl

private theorem arithmetic (u : Bool) (x y : Bits) (h : x.length = y.length) :
    val (Add.out rule false u x y) + 2^x.length * bit (Add.flag rule u x y) +
      val y + 1 = val x + 2^x.length + bit u := by
  induction x generalizing u y with
  | nil =>
    cases y with
    | nil => change 0 + 2^0 * bit u + 0 + 1 = 0 + 2^0 + bit u; ring
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [Add.out_cons,Add.flag_cons,val,val,val,List.length_cons,pow_succ,
        mul_comm (2^x.length) 2,mul_assoc]
      have q := ih (rule a b u).2 y (by simpa using h)
      have l : bit (rule a b u).1 + 2*bit (rule a b u).2 + bit b =
          bit a + bit u + 1 := by
        have e := WG.Bin.cell a (!b) u
        have sum : bit (!b) + bit b = 1 := by cases b <;> decide
        change bit (digit a (!b) u) + 2*bit (carry a (!b) u) + bit b = _
        omega
      omega

theorem difference (x y : Bits) (h : x.length = y.length) :
    val (diff x y) + 2^x.length * bit (ok x y) + val y = val x + 2^x.length :=
  Nat.add_right_cancel (arithmetic true x y h)

theorem ok_iff (x y : Bits) (h : x.length = y.length) :
    ok x y = true ↔ val y ≤ val x := by
  have d := difference x y h
  have b := WG.Bin.val_lt (diff x y)
  rw [diff_length] at b
  cases e : ok x y <;> rw [e] at d <;> simp [bit] at d ⊢ <;> omega

theorem diff_value (x y : Bits) (h : x.length = y.length) (le : val y ≤ val x) :
    val (diff x y) = val x - val y := by
  have r := difference x y h
  rw [(ok_iff x y h).mpr le, show bit true = 1 from rfl,mul_one] at r
  omega

theorem residue_value (x y : Bits) (h : x.length = y.length) :
    val (residue x y) = if val y ≤ val x then val x - val y else val x := by
  unfold residue
  simp only [ok_iff x y h]
  split
  · exact diff_value x y h (by assumption)
  · rfl

/-- Expose the last bit as a raw flag and restore the order of the rest. -/
def unpack : Op := flipP 0 1 ~~ .pop 1 ~~ grab 1 (fun b => flipP 1 0 ~~ .push 0 b)

theorem unpackPass (x : Bits) (b : Bool) :
    Pass unpack (digits (x ++ [b])) (b :: digits x) (18*x.length+28) := by
  intro t
  rw [initial,initial,List.cons_append]
  have p := send01 (a:=t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) (x++[b])
  rw [List.append_nil,List.reverse_append,List.length_append] at p
  have q := send10 (a:=t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) x.reverse
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at q
  have r := q.seq (atop0 b)
  have s := grab1 (k:=fun v => flipP 1 0 ~~ .push 0 v) (v:=b) r
  exact (p.seq ((discard1 true).seq s)).le (by simp; omega)

theorem grabPass {b : Bool} {k : Bool → Op} {x y : Bits} {n : ℕ}
    (h : Pass (k b) x y n) : Pass (grab 0 k) (b::x) y (n+3) := by
  intro t
  rw [List.cons_append,initial]
  have r := h t
  rw [initial] at r
  exact (grab0 (k:=k) (v:=b) r).le (by omega)

theorem pushPass (x : Bits) (b : Bool) : Pass (.push 0 b) x (b::x) 1 := by
  intro t
  rw [List.cons_append,initial,initial]
  exact atop0 b

/-- One subtraction produces both the comparison and the low bits. -/
def subtract : Op := Add.scan rule true true ~~ unpack

theorem subtractPass (x y : Bits) (h : x.length = y.length) :
    Pass subtract (digits x ++ digits y) (ok x y :: digits (diff x y)) (80*(x.length+1)) := by
  have p := Add.scanPass rule true true x y h
  rw [Add.out_split _ _ _ _ h] at p
  exact (p.thenDo (unpackPass (diff x y) (ok x y))).le (by rw [diff_length]; omega)

def cmp : Op := subtract ~~ grab 0 (fun b => dropWord ~~ .push 0 b)

theorem cmpPass (x y : Bits) (h : x.length = y.length) :
    Pass cmp (digits x ++ digits y) [decide (val y ≤ val x)] (90*(x.length+1)) := by
  rw [show decide (val y ≤ val x) = ok x y by simp [← ok_iff x y h]]
  have q := (drop_ok (diff x y)).thenDo (pushPass [] (ok x y))
  have r := grabPass (k:=fun b => dropWord ~~ .push 0 b) (b:=ok x y) q
  exact ((subtractPass x y h).thenDo r).le (by rw [diff_length]; omega)

def chooseResult : Op :=
  grab 0 (fun b => (if b then dip dropWord else dropWord) ~~ .push 0 b)

private theorem selectPass (x z : Bits) (b : Bool) (h : z.length = x.length) :
    Pass chooseResult (b :: (digits z ++ digits x))
      (b :: digits (if b then z else x)) (30*(x.length+1)) := by
  unfold chooseResult
  cases b
  · have p := (drop_ok z).keep (digits x)
    have s := p.thenDo (pushPass (digits x) false)
    exact (grabPass (k:=fun b => (if b then dip dropWord else dropWord) ~~ .push 0 b)
      (b:=false) s).le (by omega)
  · have p := (drop_ok x).dipWord z
    rw [List.append_nil] at p
    have s := p.thenDo (pushPass (digits z) true)
    exact (grabPass (k:=fun b => (if b then dip dropWord else dropWord) ~~ .push 0 b)
      (b:=true) s).le (by omega)

/-- Inputs X,Y. Output the comparison bit and X-Y when Y ≤ X, or X otherwise. -/
def conditional : Op := clone ~~ dip exchange ~~ subtract ~~ chooseResult

theorem condPass (x y : Bits) (h : x.length = y.length) :
    Pass conditional (digits x ++ digits y) (ok x y :: digits (residue x y))
      (300*(x.length+1)) := by
  have p := (clone_ok x).keep (digits y)
  rw [List.append_assoc] at p
  have q := (exchange_ok x y).dipWord x
  rw [← List.append_assoc (digits x) (digits y)] at q
  have r := (subtractPass x y h).keep (digits x)
  rw [List.cons_append] at r
  have s := selectPass x (diff x y) (ok x y) (diff_length x y)
  exact (p.thenDo (q.thenDo (r.thenDo s))).le (by omega)

#print axioms difference
#print axioms diff_value
#print axioms ok_iff
#print axioms residue_value
#print axioms subtractPass
#print axioms cmpPass
#print axioms condPass
end FastLaw.TM.Sub
