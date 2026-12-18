import ModCode

namespace FastLaw.TM
open WG.Tape WG.Gen

variable {ι : Type} {b k : ι → ℕ} {x v : ι → Bits}

/-- Drop a unary number of bits, saturating at the empty list. -/
theorem F.dropBits (a : F b x v) (n : F b x (fun i => un (k i))) :
    F b x (fun i => (v i).drop (k i)) := by
  refine n.scan (s:=fun i t => (v i).drop t) (by simpa using a)
    (Small.mono (a.dst.sub (fun j : Ix k => j.val.1)) (fun i => by
      rw [List.length_drop]; exact Nat.sub_le ..)) ?_
  intro κ j t u _ _ _ state
  refine state.tail.congr fun i => ?_
  rw [← List.drop_drop]
  cases (v (j i)).drop (t i) <;> rfl

/-- Read at most the requested number of bits. No padding is added. -/
theorem F.takeBits (a : F b x v) (n : F b x (fun i => un (k i))) :
    F b x (fun i => (v i).take (k i)) := by
  refine n.scan (s:=fun i t => (v i).take t) (by simpa using F.const a.src [])
    (Small.mono (a.dst.sub (fun j : Ix k => j.val.1)) (fun i => by
      rw [List.length_take]; exact min_le_right ..)) ?_
  intro κ j t u _ env idx state
  have next := (a.weaken j env).dropBits idx
  refine (next.isEmpty.branch state (state.append next.head)).congr fun i => ?_
  by_cases h : t i < (v (j i)).length
  · rw [List.drop_eq_getElem_cons h,List.take_succ_eq_append_getElem h]
    rfl
  · have le := not_lt.mp h
    rw [List.drop_eq_nil_of_le le, List.take_of_length_le le,
      List.take_of_length_le (le.trans (Nat.le_succ _))]
    rfl

#print axioms F.dropBits
#print axioms F.takeBits

end FastLaw.TM
