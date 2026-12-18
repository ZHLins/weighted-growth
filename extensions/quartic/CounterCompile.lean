import CounterBasis
import VBinSub

namespace FastLaw.TM.Search.Game
open WG.Tape WG.Input WG.Gen
open WG.Bin (val val_lt)
variable {I J : Type} (G : Game I) {j : J → I} {x v : J → Bits} {b : J → ℕ}

theorem split_run (k : V b x (fun i => G.key (j i))) (a : V b x v) :
    V b x (fun i => G.splitAtWord (j i) (v i)) := by
  have bit (z : Bool) := k.pair ((V.const a.src [z]).append a)
  exact (V.const a.src [true]).append ((bit false).wrap.append
    ((V.const a.src [true]).append (bit true)))

private theorem prev_run (a : V b x v) (pos : ∀ i, val (v i) ≠ 0) :
    V b x (fun i => fixed (v i).length (val (v i) - 1)) := by
  have l (i : J) : 0 < (v i).length := by
    have e := val_lt (v i)
    have h := pos i
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at e
    omega
  have one := (V.const a.src [true]).append a.tail.binaryZero
  have len (i : J) : (v i).length = ([true] ++ fixed (v i).tail.length 0).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,fixed_length,List.length_tail]
    have := l i
    omega
  refine (a.binarySub one len).congr fun i => ?_
  rw [List.singleton_append,WG.Bin.val_high,fixed_exact (by positivity : 0 < 2^(v i).tail.length)]


theorem smaller_run (k : V b x (fun i => G.key (j i))) (a : V b x v) :
    V b x (fun i => G.smallerWords (j i) (v i)) := by
  refine a.binaryIsZero.ite ?_ ?_
  · refine (V.const (a.src.sub Subtype.val) (tip false)).congr fun i => ?_
    rw [smallerWords,ite_eq_left (of_decide_eq_true i.property)]
  · let sub := fun i : {i // decide (val (v i) = 0) = false} => i.val
    have p := prev_run (a.sub sub) (fun i => of_decide_eq_false i.property)
    exact (G.split_run (j:=fun i => j (sub i)) (k.sub sub) p).congr fun i => by
      rw [smallerWords,ite_eq_right (of_decide_eq_false i.property)]

theorem counter_step (m : G.Linear) : G.Expander := by
  let idx := fun a : G.Phase => a.val.1
  let word := fun a : G.Phase => a.val.2
  have len : Sized (fun i => G.cost (idx i)) word := by
    apply ((m.1.dst.number.sub idx).add (Lin.num _ 1)).mono
    intro a
    change a.val.2.length ≤ G.size a.val.1 + 1
    rcases a.property with e|e
    · simp [e]
    exact e.le
  have whole := V.refl ((m.1.src.sub idx).duo len)
  have cv := whole.snd
  have size := m.1.weaken idx whole.fst
  refine cv.isEmpty.ite ?_ ?_
  · refine ((G.split_run (j:=idx) whole.fst size).sub Subtype.val).congr fun a => ?_
    rw [nextCounter,ite_eq_left a.property]
  · let T := {a : G.Phase // (word a).isEmpty = false}
    have len' (a : T) : (word a.val).tail.length = G.size (idx a.val) := by
      rcases a.val.property with e|e
      · have h := a.property
        simp [word,e] at h
      simp [word,idx,e]
    have n := cv.sub (fun a : T => a.val)
    have k := whole.fst.sub (fun a : T => a.val)
    have walk := G.smaller_run (j:=fun a => idx a.val) k n.tail
    let f := fun a : T => (⟨(idx a.val,(word a.val).tail),len' a⟩ : G.Full)
    have check := m.2.weaken f (k.pair n.tail)
    refine (n.head.branch walk check).congr fun a => ?_
    rw [nextCounter,ite_eq_right (Bool.eq_false_iff.mp a.property)]

/-- A single program suffices for every input in the family. The
scratch bound for the local test appears additively, not once per frame. -/
theorem linear_compile (ok : G.Spec) (m : G.Linear)
    (start : J → I) {z : J → Bits}
    (first : V (fun j => G.cost (start j)) z (fun j => G.key (start j)))
    (W : J → ℕ) (wide : ∀ j i, G.cost i = G.cost (start j) →
      G.size i = G.size (start j) → (G.key i).length ≤ W j)
    (stack : Lin (fun j => G.cost (start j))
      (fun j => (G.rank (start j)+1) * (W j+G.size (start j)+1))) :
    ∃ (q : Op) (L : J → ℕ), Lin (fun j => G.cost (start j)) L ∧ ∀ j,
      BRun (L j) q (init (digits (z j))) (init [G.answer (start j)]) := by
  have f := first.pair (V.const first.src [])
  exact G.run_counter ok (G.counter_step m) start (z:=z)
    (f.both (V.const f.src [])) W wide stack

#print axioms split_run
#print axioms smaller_run
#print axioms counter_step
#print axioms linear_compile
end FastLaw.TM.Search.Game
