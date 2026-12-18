import CounterGame
import Lin

namespace FastLaw.TM.Search.Game
open WG.Tape WG.Input WG.Gen
variable {I : Type} (G : Game I)

/-- The key suffices to construct the witness width and, given one
complete witness, to evaluate the terminal test or produce child keys. -/
def Linear : Prop :=
  V G.cost G.key (fun i => un (G.size i)) ∧
  V (fun a : G.Full => G.cost a.val.1) (fun a => G.addr a.val.1 a.val.2)
    (fun a => G.finish a.val.1 a.val.2)

abbrev Phase := {p : I × Bits // p.2 = [] ∨ p.2.length = G.size p.1 + 1}

def Expander : Prop :=
  V (fun a : G.Phase => G.cost a.val.1) (fun a => G.addr a.val.1 a.val.2)
    (fun a => G.nextCounter a.val.1 a.val.2)

theorem counter_handlers (m : G.Expander) :
    ∃ (p : Op) (k : ℕ), ∀ b d w, (∀ i, G.cost i = b → G.size i = d → (G.key i).length ≤ w) →
      Serves p (2*w + 2*d + 4) (k*(b+1)) (G.counterEdges b d) := by
  obtain ⟨_,k,p,t⟩ := m
  refine ⟨p,k,?_⟩
  rintro _ _ w wide _ _ ⟨i,s,rfl,rfl,hs,rfl,rfl⟩
  refine ⟨?_,t ⟨(i,s),hs⟩⟩
  have hi := wide i rfl rfl
  simp only [addr,duo,List.length_append,digits_len]
  rcases hs with rfl | hs
  · rw [List.length_nil];omega
  omega

private theorem stack_bound (r w d : ℕ) :
    (2*(r+1)+1) * (100*(2*w+2*d+4+1)) ≤ 1500*((r+1)*(w+d+1)) := by
  calc
    _ ≤ 3*(r+1) * (500*(w+d+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem run_counter_shown {J : Type} (ok : G.Spec) (m : G.Expander)
    (start : J → I) {z : J → Bits}
    (setup : Space (fun j => G.cost (start j)) (fun j => digits (z j))
      (fun j => digits (G.root (start j)) ++ [false]))
    (W : J → ℕ) (wide : ∀ j i, G.cost i = G.cost (start j) →
      G.size i = G.size (start j) → (G.key i).length ≤ W j)
    (stack : Lin (fun j => G.cost (start j))
      (fun j => (G.rank (start j)+1) * (W j+G.size (start j)+1))) :
    ∃ (s p : Op) (L : J → ℕ), Lin (fun j => G.cost (start j)) L ∧
      (∀ j, ∃ n, Runs s (init (digits (z j))) (init (digits (G.root (start j)) ++ [false])) n) ∧
      (∀ j, ∃ w u, Serves p w u (G.counterEdges (G.cost (start j)) (G.size (start j)))) ∧
      ∀ j, BRun (L j) (setupOp s p) (init (digits (z j))) (init [G.answer (start j)]) := by
  let b := fun j => G.cost (start j)
  obtain ⟨p,k,h⟩ := G.counter_handlers m
  obtain ⟨u,s,r⟩ := setup
  have bd := (Lin.self b).add (Lin.num b 1)
  have need := (((bd.scale u).add (bd.scale k)).add (stack.scale 1500)).add (Lin.num b 1)
  have initial (j : J) : BRun (u*(b j+1)) s (init (digits (z j)))
      (init (digits (G.root (start j)) ++ [false])) := by
    simpa only [List.append_nil,List.length_nil,Nat.add_zero] using r j []
  refine ⟨s,p,_,need,fun j => (initial j).runs,fun j => ⟨_,_,h _ _ _ (wide j)⟩,fun j => ?_⟩
  have a := initial j
  refine .seq (a.mono ?_) (LTree.exec (h _ _ (W j) (wide j)) (G.counter_build ok (start j)) ?_)
  · dsimp only [b];omega
  have := stack_bound (G.rank (start j)) (W j) (G.size (start j))
  dsimp only [b]
  omega

theorem run_counter {J : Type} (ok : G.Spec) (m : G.Expander)
    (start : J → I) {z : J → Bits}
    (setup : Space (fun j => G.cost (start j)) (fun j => digits (z j))
      (fun j => digits (G.root (start j)) ++ [false]))
    (W : J → ℕ) (wide : ∀ j i, G.cost i = G.cost (start j) →
      G.size i = G.size (start j) → (G.key i).length ≤ W j)
    (stack : Lin (fun j => G.cost (start j))
      (fun j => (G.rank (start j)+1) * (W j+G.size (start j)+1))) :
    ∃ (q : Op) (L : J → ℕ), Lin (fun j => G.cost (start j)) L ∧ ∀ j,
      BRun (L j) q (init (digits (z j))) (init [G.answer (start j)]) := by
  obtain ⟨s,p,L,c,_,_,r⟩ := G.run_counter_shown ok m start (z:=z) setup W wide stack
  exact ⟨setupOp s p,L,c,r⟩

#print axioms counter_handlers
#print axioms run_counter_shown
#print axioms run_counter
end FastLaw.TM.Search.Game
