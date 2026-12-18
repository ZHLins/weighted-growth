import GameTape
import ModBounds

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen FastLaw.Residue Hom

/-- One modulus and one positive-word target. The two size inequalities
are invariants derived from the input. -/
structure Goal where
  data : Case
  q : ℕ
  lo : 2 ≤ q
  hi : q ≤ limit data
  k : ℕ
  ok : k ≤ 6*data.d^3
  X : Mat (ZMod q) data.d

abbrev Idx := Case ⊕ Goal
def packet (i : Case) := i.d*i.d*i.roomBits
def count (i : Case) := i.slots + (packet i + packet i)
def code (r : Goal) := duo (fixed r.data.roomBits r.q)
  (duo (un r.k) (zmcode r.data.roomBits r.X))
def key : Idx → Bits
  | .inl i => duo i.bits []
  | .inr r => duo r.data.bits (code r)
def data : Idx → Case
  | .inl i => i
  | .inr r => r.data
def rank : Idx → ℕ
  | .inl i => 6*i.d^3+1
  | .inr r => r.k
def accept : Idx → Bool
  | .inl i => !(Hom.answer i.A)
  | .inr r =>
    let _ := nonzero r.lo
    reach (gen r.data r.q) r.k r.X

def bitsQ (i : Case) (v : Bits) := v.take i.slots
def chosen (i : Case) (v : Bits) := i.modulus (bitsQ i v)
def first (i : Case) (q : ℕ) (v : Bits) :=
  draw i.d q i.roomBits ((v.drop i.slots).take (packet i))
def second (i : Case) (q : ℕ) (v : Bits) :=
  draw i.d q i.roomBits ((v.drop i.slots).drop (packet i))

def down (i : Case) (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ limit i)
    (k : ℕ) (h : k ≤ 6*i.d^3) (X : Mat (ZMod q) i.d) :=
  Sum.inr (α:=Case) (Goal.mk i q lo hi k h X)
def startChild (i : Case) (v : Bits) (X : Mat (ZMod (chosen i v)) i.d) :=
  down i (chosen i v) (i.mod_lower _) (i.mod_upper _) (6*i.d^3) le_rfl X
def child (r : Goal) (X : Mat (ZMod r.q) r.data.d) :=
  down r.data r.q r.lo r.hi (r.k-1) ((Nat.sub_le ..).trans r.ok) X

def test (i : Case) (v : Bits) :=
  let X := first i (chosen i v) v
  let Y := second i (chosen i v) v
  decide ((compact X Y).1 ≠ (compact X Y).2)
def factor (r : Goal) (v : Bits) :=
  let X := first r.data r.q v
  let Y := second r.data r.q v
  decide (X = r.X) || decide (X * Y = r.X)

def check : Idx → Bits → Bool
  | .inl i,v => test i v &&
      (accept (startChild i v (first i (chosen i v) v)) &&
       accept (startChild i v (second i (chosen i v) v)))
  | .inr r,v => if r.k = 0 then accept (.inr r)
      else factor r v && (accept (child r (first r.data r.q v)) &&
        accept (child r (second r.data r.q v)))

def join (flag : Bool) (l r : Idx) :=
  if flag then fork false (duo (key l) []) (duo (key r) []) else tip false
def finishNode : Idx → Bits → Bits
  | .inl i,v => join (test i v) (startChild i v (first i (chosen i v) v))
        (startChild i v (second i (chosen i v) v))
  | .inr r,v => if r.k = 0 then tip (accept (.inr r)) else
        join (factor r v) (child r (first r.data r.q v)) (child r (second r.data r.q v))

def game : Game Idx :=
  ⟨fun a => (data a).pay,key,fun a => count (data a),rank,accept,check,finishNode⟩

theorem leaves (j : Idx) (v : Bits) :
    game.finish j v = tip (game.check j v) ∨
    ∃ l r, game.cost l = game.cost j ∧ game.cost r = game.cost j ∧
      game.size l = game.size j ∧ game.size r = game.size j ∧
      game.rank l < game.rank j ∧ game.rank r < game.rank j ∧
      game.finish j v = fork false (game.root l) (game.root r) ∧
      game.check j v = (game.answer l && game.answer r) := by
  cases j with
  | inl i =>
    dsimp only [game]
    cases e : test i v
    · left; simp [finishNode,check,e,join]
    right
    refine ⟨startChild i v (first i (chosen i v) v), startChild i v (second i (chosen i v) v),
      rfl,rfl,rfl,rfl,Nat.lt_succ_self _,Nat.lt_succ_self _,?_,?_⟩
    · rw [finishNode,e]; rfl
    rw [check,e,Bool.true_and]
  | inr r =>
    dsimp only [game]
    by_cases z : r.k = 0
    · left; simp [finishNode,check,z]
    cases e : factor r v
    · left; simp [finishNode,check,z,e,join]
    have lt : r.k-1 < r.k := by omega
    right
    refine ⟨child r (first r.data r.q v),child r (second r.data r.q v),
      rfl,rfl,rfl,rfl,lt,lt,?_,?_⟩
    · rw [finishNode,ite_eq_right z,e]; rfl
    rw [check,ite_eq_right z,e,Bool.true_and]

#print axioms leaves
end FastLaw.TM.Search
