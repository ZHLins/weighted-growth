import TreeCode

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen

def Handles (p : Op) (W : ℕ) (R : Bits → Bits → Prop) :=
  ∀ x y, R x y → x.length ≤ W ∧ ∃ t ≤ W, Pass p (digits x) (digits y) t

variable {p : Op} {L W n : ℕ} {x y : Bits} {R : Bits → Bits → Prop} {b : Bool}
theorem Tree.width (h : Handles p W R) (v : Tree R n x b) : x.length ≤ W := by
  induction v with
  | leaf e => exact (h _ _ e).1
  | node e => exact (h _ _ e).1
  | larger _ _ ih => exact ih

abbrev Loop (L : ℕ) (p : Op) (x y : Bits) :=
  BRun L (.loop 0 (act p)) (init x) (init y)

theorem bounded_pass {t : ℕ} (h : Pass p x y t) (s : Bits)
    (e : x.length+s.length+t ≤ L) : BRun L p (init (x++s)) (init (y++s)) := by
  have le : (x++s).length ≤ L-t := by rw [List.length_append];omega
  apply BRun.of_runs (h s)
  intro j
  have := Caps.init le j
  omega

theorem Tree.segment (h : Handles p W R) (v : Tree R n x b)
    (s : Bits) (size : (n+1)*(100*(W+1)) + s.length ≤ L)
    (last : Loop L p (ret b ++ s) y) : Loop L p (call x ++ s) y := by
  induction v generalizing s with
  | larger _ e ih =>
    exact ih s ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ e)) _).trans size) last
  | @leaf n x a e =>
    obtain ⟨u,t,bnd,one⟩ := h _ _ e
    rw [Nat.succ_mul] at size
    exact .more rfl (bounded_pass (on_leaf one) s (by simp only [call,List.length_cons,digits_len];omega)) last
  | @node n x g l r a b e left right il ir =>
    obtain ⟨u,t,bnd,one⟩ := h _ _ e
    have rl := right.width h
    have ll := left.width h
    rw [Nat.succ_mul (n+1)] at size
    have cont : Loop L p (afterVal a g r ++ s) y := by
      unfold afterVal
      unfold gate at last
      split
      · rename_i eq
        rw [ite_eq_left eq] at last
        exact last
      · rename_i ne
        rw [ite_eq_right ne] at last
        exact ir s (by omega) last
    have retRun : Loop L p ((ret a ++ wait g r) ++ s) y :=
      .more rfl (bounded_pass (on_return p a g r) s (by
        simp only [ret,wait,List.length_append,List.length_cons,List.length_nil,digits_len];omega)) cont
    rw [List.append_assoc] at retRun
    have child := il (wait g r ++ s) (by
      simp only [wait,List.length_append,digits_len,List.length_cons];omega) retRun
    rw [← List.append_assoc] at child
    exact .more rfl (bounded_pass (on_node one) s (by simp only [call,List.length_cons,digits_len];omega)) child

def solve (p : Op) := Op.seq start (.seq (.loop 0 (act p)) (.pop 0))
theorem Tree.exec (h : Handles p W R) (v : Tree R n x b)
    (size : (n+1)*(100*(W+1)) + 1 ≤ L) :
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

#print axioms Tree.width
#print axioms bounded_pass
#print axioms Tree.segment
#print axioms Tree.exec
end FastLaw.TM.Search
