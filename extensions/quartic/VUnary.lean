import VScan

namespace FastLaw.TM
open WG.Tape WG.Gen
variable {ι : Type} {b n m : ι → ℕ} {x : ι → Bits}

theorem V.minus (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    V b x (fun i => un (m i-n i)) := by
  have size := a.dst.number.sub (fun j : Ix n => j.val.1)
  refine c.scan (s := fun i k => un (m i-k)) a
    ((size.mono (fun _ => Nat.sub_le _ _)).unary) ?_
  intro κ j k u _ _ _ v
  exact v.tail.congr fun i => by simp [un,Nat.sub_sub]

theorem V.natLt (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    V b x (fun i => [decide (m i < n i)]) :=
  (c.minus a).nonempty.congr fun i => by
    by_cases e : m i < n i <;>
      simp [un,Nat.sub_eq_zero_iff_le,e,show n i ≤ m i ↔ ¬ m i < n i from not_lt.symm]

theorem V.natEq (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    V b x (fun i => [decide (m i = n i)]) :=
  ((a.natLt c).branch (V.const a.src [false]) ((c.natLt a).branch
    (V.const a.src [false]) (V.const a.src [true]))).congr fun i => by
      rcases lt_trichotomy (m i) (n i) with h|h|h
      · simp [h,h.ne]
      · simp [h]
      · simp [h,h.ne',h.not_gt]

#print axioms V.minus
#print axioms V.natLt
#print axioms V.natEq
end FastLaw.TM
