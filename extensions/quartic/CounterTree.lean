import PolySpace

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen
local infixr:65 " ~~ " => Op.seq

/-- Only a descent to the left adds a pending continuation. After the
left answer returns, a descent to the right is a tail call. -/
inductive LTree (R : Bits → Bits → Prop) : ℕ → Bits → Bool → Prop where
 | leaf {n x a} : R x (tip a) → LTree R n x a
 | node {n x g l r a b} : R x (fork g l r) → LTree R n l a → LTree R (n+1) r b →
     LTree R (n+1) x (gate g a b)
 | larger {n j x b} : LTree R n x b → n ≤ j → LTree R j x b

/-- W bounds the size of a single pending address; P is the scratch
space for any one expansion, reclaimed before entering a child. -/
def Serves (p : Op) (W P : ℕ) (R : Bits → Bits → Prop) :=
  ∀ x y, R x y → x.length ≤ W ∧ ∀ s : Bits,
    BRun (P + s.length) p (init (digits x ++ s)) (init (digits y ++ s))

variable {p : Op} {L W P n : ℕ} {x y l r : Bits} {R : Bits → Bits → Prop} {a b g : Bool}
theorem LTree.width (h : Serves p W P R) (v : LTree R n x b) : x.length ≤ W := by
  induction v with
  | leaf e => exact (h _ _ e).1
  | node e => exact (h _ _ e).1
  | larger _ _ ih => exact ih

private theorem enter_leaf (s : Bits)
    (h : BRun L p (init (digits x ++ s)) (init (digits (tip a) ++ s)))
    (size : 2*x.length+60+s.length ≤ L) :
    BRun L (act p) (init (call x ++ s)) (init (ret a ++ s)) := by
  have u := (Case.emit_pass a).thenDo ((literal [true,false]).keep [a])
  have v := no (p:=.pop 0 ~~ peel ~~ start) ((cut false _).thenDo u)
  have t := (cut true _).thenDo v
  refine .seq (bounded_pass (cut true (true :: digits x)) s (by simp [digits_len];omega))
    (.yes rfl (.seq (bounded_pass (cut true (digits x)) s (by simp [digits_len];omega))
      (.seq h ?_)))
  exact bounded_pass t s (by simp [digits_len];omega)

private theorem enter_node (s : Bits)
    (h : BRun L p (init (digits x ++ s)) (init (digits (fork g l r) ++ s)))
    (size : 2*x.length+40*l.length+4*r.length+70+s.length ≤ L) :
    BRun L (act p) (init (call x ++ s)) (init ((call l ++ wait g r) ++ s)) := by
  have u := (peel_ok l (g::r)).thenDo ((literal [true,true]).keep _)
  have v := yes (q:=.pop 0 ~~ Case.emit ~~ report) ((cut true _).thenDo u)
  have t := (cut true _).thenDo v
  refine .seq (bounded_pass (cut true (true :: digits x)) s (by simp [digits_len];omega))
    (.yes rfl (.seq (bounded_pass (cut true (digits x)) s (by simp [digits_len];omega))
      (.seq h ?_)))
  exact bounded_pass t s (by simp [digits_len];omega)

theorem LTree.segment (h : Serves p W P R) (v : LTree R n x b)
    (s : Bits) (size : P + (n+1)*(100*(W+1)) + s.length ≤ L)
    (last : Loop L p (ret b ++ s) y) : Loop L p (call x ++ s) y := by
  induction v generalizing s with
  | larger _ e ih =>
    exact ih s ((Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ e)) _) _).trans size) last
  | @leaf n x a e =>
    obtain ⟨u,one⟩ := h _ _ e
    rw [Nat.succ_mul] at size
    exact .more rfl (enter_leaf s ((one s).mono (by omega)) (by omega)) last
  | @node n x g l r a b e left right il ir =>
    obtain ⟨u,one⟩ := h _ _ e
    have rl := right.width h
    have ll := left.width h
    have cont : Loop L p (afterVal a g r ++ s) y := by
      unfold afterVal
      unfold gate at last
      split
      · rename_i eq
        rw [ite_eq_left eq] at last
        exact last
      · rename_i ne
        rw [ite_eq_right ne] at last
        exact ir s size last
    rw [Nat.succ_mul (n+1)] at size
    have retRun : Loop L p ((ret a ++ wait g r) ++ s) y :=
      .more rfl (bounded_pass (on_return p a g r) s (by
        simp only [ret,wait,List.length_append,List.length_cons,List.length_nil,digits_len];omega)) cont
    rw [List.append_assoc] at retRun
    have child := il (wait g r ++ s) (by
      simp only [wait,List.length_append,digits_len,List.length_cons];omega) retRun
    rw [← List.append_assoc] at child
    exact .more rfl (enter_node s ((one s).mono (by omega)) (by omega)) child

theorem LTree.exec (h : Serves p W P R) (v : LTree R n x b)
    (size : P + (n+1)*(100*(W+1)) + 1 ≤ L) :
    BRun L (solve p) (init (digits x ++ [false])) (init [b]) := by
  have z := v.width h
  have t := size
  rw [Nat.succ_mul] at t
  have cutLast : BRun L (.pop 0) (init [false,b]) (init [b]) :=
    bounded_pass (cut false [b]) [] (by simp; omega)
  have endLoop : Loop L p [false,b] [false,b] := .stop rfl cutLast.src
  have last : Loop L p (ret b ++ [false]) [false,b] :=
    .more rfl (bounded_pass (on_final p b) [] (by simp [ret];omega)) endLoop
  exact .seq (bounded_pass (literal [true,true]) (digits x ++ [false]) (by simp [digits_len];omega))
    (.seq (v.segment h [false] size last) cutLast)

#print axioms LTree.width
#print axioms LTree.segment
#print axioms LTree.exec
end FastLaw.TM.Search
