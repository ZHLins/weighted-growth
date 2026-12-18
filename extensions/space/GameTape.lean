import GameTree

namespace FastLaw.TM.Search.Game
open WG.Tape WG.Gen WG.Input
variable {I : Type} (G : Game I)

abbrev Full := {p : I × Bits // p.2.length = G.size p.1}
abbrev Prefix := {p : I × Bits // p.2.length ≤ G.size p.1}

def Machine : Prop :=
  F G.cost G.key (fun i => un (G.size i)) ∧
  F (fun a : G.Full => G.cost a.val.1) (fun a => G.addr a.val.1 a.val.2)
    (fun a => G.finish a.val.1 a.val.2)

theorem one_step (m : G.Machine) :
    F (fun a : G.Prefix => G.cost a.val.1) (fun a => G.addr a.val.1 a.val.2)
      (fun a => G.expand a.val.1 a.val.2) := by
  let idx := fun a : G.Prefix => a.val.1
  let val := fun a : G.Prefix => a.val.2
  have len : Fits (fun i => G.cost (idx i)) val :=
    ((m.1.dst.number.sub idx).mono (s:=fun a => (val a).length) fun a => a.property)
  have whole := F.refl ((m.1.src.sub idx).duo len)
  have cv := whole.snd
  have size := m.1.weaken idx whole.fst
  refine (cv.length.natEq size).ite ?_ ?_
  · let f := fun a : {a : G.Prefix // decide ((val a).length = G.size (idx a)) = true} =>
      (⟨a.val.val,of_decide_eq_true a.property⟩ : G.Full)
    exact (m.2.sub f).congr fun a => by
      dsimp only [f]
      rw [expand,ite_eq_left (of_decide_eq_true a.property)]
  · have bit (z : Bool) := whole.fst.pair ((F.const cv.src [z]).append cv)
    have out := (F.const cv.src [true]).append ((bit false).wrap.append
      ((F.const cv.src [true]).append (bit true)))
    exact (out.sub Subtype.val).congr fun a => by
      rw [expand,ite_eq_right (of_decide_eq_false a.property)]
      rfl

theorem handlers (m : G.Machine) :
    ∃ (p : Op) (k : ℕ), ∀ b, Handles p ((b+2)^k) (G.edges b) := by
  obtain ⟨⟨k,h⟩,p,t,⟨l,g⟩,r⟩ := G.one_step m
  refine ⟨p,max k l,?_⟩
  rintro b x y ⟨i,s,rfl,e,rfl,rfl⟩
  let a : G.Prefix := ⟨(i,s),e⟩
  exact ⟨(h a).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
    t a,(g a).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)),r a⟩

def setupOp (s p : Op) := Op.seq s (solve p)

theorem compile {J : Type} (ok : G.Spec) (m : G.Machine)
    (start : J → I) {z : J → Bits}
    (first : F (fun j => G.cost (start j)) z (fun j => G.key (start j)))
    (rank : Small (fun j => G.cost (start j)) (fun j => G.rank (start j))) :
    ∃ (q : Op) (L : J → ℕ), Small (fun j => G.cost (start j)) L ∧ ∀ j,
      BRun (L j) q (init (digits (z j))) (init [G.answer (start j)]) := by
  let b := fun j => G.cost (start j)
  obtain ⟨p,k,h⟩ := G.handlers m
  have f := first.pair (F.const first.src [])
  obtain ⟨s,t,ht,r⟩ := f.both (F.const f.src [])
  have one := Small.num b 1
  have dep : Small b (fun j => G.depth (start j)) :=
    (rank.add one).mul (((m.1.dst.number).sub start).add one)
  have base : Small b (fun j => (b j + 2)^k) := ⟨k,fun _ => le_rfl⟩
  have need := ((dep.add one).mul ((Small.num b 100).mul (base.add one))).add one
  have initSize := first.src.pack
  refine ⟨setupOp s p,_,((Small.add initSize ht).add need),fun j => ?_⟩
  have a : BRun ((digits (z j)).length+t j) s (init (digits (z j)))
      (init (digits (G.root (start j)) ++ [false])) := by
    have pass := bounded_pass (L:=(digits (z j)).length+t j) (r j) [] (by simp)
    rw [List.append_nil,List.append_nil] at pass
    exact pass
  exact .seq (a.mono (Nat.le_add_right ..))
    (Tree.exec (h (b j)) (G.build ok (start j)) (Nat.le_add_left ..))

#print axioms one_step
#print axioms handlers
#print axioms compile
end FastLaw.TM.Search.Game
