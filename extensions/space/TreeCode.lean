import HWRun
import ModDecision

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen
local infixr:65 " ~~ " => Op.seq

def tip (b : Bool) : Bits := [false,b]
def fork (g : Bool) (x y : Bits) : Bits := true :: (digits x ++ g :: y)
def gate (g a b : Bool) : Bool := if a = g then a else b

/-- The height counts pending binary branches. A gate short-circuits
when the left answer equals g (true for disjunction). -/
inductive Tree (R : Bits → Bits → Prop) : ℕ → Bits → Bool → Prop where
 | leaf {n x a} : R x (tip a) → Tree R n x a
 | node {n x g l r a b} : R x (fork g l r) → Tree R n l a → Tree R n r b →
     Tree R (n+1) x (gate g a b)
 | larger {n j x b} : Tree R n x b → n ≤ j → Tree R j x b

def call (x : Bits) := true :: true :: digits x
def ret (b : Bool) : Bits := [true,false,b]
def wait (g : Bool) (y : Bits) := digits (g::y)
def start : Op := pushAll 0 [true,true]
def report : Op := pushAll 0 [true,false]
def finish (b : Bool) : Op := pushAll 0 [false,b]
def enter (p : Op) :=
  .pop 0 ~~ p ~~ .pop 0 ~~ .cond 0
    (.pop 0 ~~ peel ~~ start)
    (.pop 0 ~~ Case.emit ~~ report)
def choose (a g : Bool) :=
  if a = g then Op.seq dropWord (pushAll 0 (ret a)) else start
def after (a : Bool) : Op := .pop 0 ~~ .cond 0
    (.pop 0 ~~ .cond 0 (.pop 0 ~~ choose a true) (.pop 0 ~~ choose a false))
    (.pop 0 ~~ finish a)
def leave : Op := .pop 0 ~~ .cond 0 (after true) (after false)
def act (p : Op) := .pop 0 ~~ .cond 0 (enter p) leave

variable {p : Op} {x l r : Bits} {n : ℕ} {a g : Bool}

theorem on_leaf (h : Pass p (digits x) (digits (tip a)) n) :
    Pass (act p) (call x) (ret a) (n+50) := by
  have u := (Case.emit_pass a).thenDo ((literal [true,false]).keep [a])
  have v := no (p:=.pop 0 ~~ peel ~~ start) ((cut false _).thenDo u)
  have t := (cut true _).thenDo (h.thenDo ((cut true _).thenDo v))
  exact ((cut true _).thenDo (yes t)).le (by simp; omega)

theorem on_node (h : Pass p (digits x) (digits (fork g l r)) n) :
    Pass (act p) (call x) (call l ++ wait g r) (n+30*l.length+60) := by
  have u := (peel_ok l (g::r)).thenDo ((literal [true,true]).keep _)
  have v := yes (q:=.pop 0 ~~ Case.emit ~~ report) ((cut true _).thenDo u)
  have t := (cut true _).thenDo (h.thenDo ((cut true _).thenDo v))
  exact ((cut true _).thenDo (yes t)).le (by simp; omega)

def afterVal (a g : Bool) (r : Bits) : Bits := if a = g then ret a else call r
theorem on_choose (a g : Bool) (r : Bits) :
    Pass (choose a g) (digits r) (afterVal a g r) (4*r.length+20) := by
  unfold choose afterVal
  split
  · exact ((drop_ok r).thenDo (literal (ret a))).le (by simp [ret])
  exact ((literal [true,true]).keep _).le (by simp)

theorem on_return (p : Op) (a g : Bool) (r : Bits) :
    Pass (act p) (ret a ++ wait g r) (afterVal a g r) (4*r.length+50) := by
  have u : Pass (.cond 0 (.pop 0 ~~ choose a true) (.pop 0 ~~ choose a false))
      (g :: digits r) (afterVal a g r) (1+(4*r.length+20)+1+1) := by
    cases g
    · exact no ((cut _ _).thenDo (on_choose a _ r))
    exact yes ((cut _ _).thenDo (on_choose a _ r))
  have v : Pass (after a) (a :: wait g r) (afterVal a g r) (4*r.length+38) :=
    ((cut a _).thenDo (yes ((cut true _).thenDo u))).le (by omega)
  have t : Pass leave (false :: a :: wait g r) (afterVal a g r) (4*r.length+41) := by
    cases a
    · exact ((cut _ _).thenDo (no v)).le (by omega)
    exact ((cut _ _).thenDo (yes v)).le (by omega)
  exact ((cut _ _).thenDo (no t)).le (by omega)

theorem on_final (p : Op) (a : Bool) :
    Pass (act p) (ret a ++ [false]) [false,a] 30 := by
  have v : Pass (after a) [a,false] [false,a] 18 :=
    ((cut a _).thenDo (no ((cut false _).thenDo (literal [false,a])))).le (by simp)
  have t : Pass leave [false,a,false] [false,a] 22 := by
    cases a
    · exact ((cut _ _).thenDo (no v)).le (by decide)
    exact ((cut _ _).thenDo (yes v)).le (by decide)
  exact ((cut _ _).thenDo (no t)).le (by decide)

#print axioms on_leaf
#print axioms on_node
#print axioms on_return
#print axioms on_final
end FastLaw.TM.Search
