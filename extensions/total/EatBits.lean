import Length
import Iter
import Branch

namespace FastLaw.TM
open WG.Tape WG.Gen
variable {ι : Type} {b : ι → ℕ} {x u : ι → Bits}

/-- Both projections are controlled for all strings, including an
incomplete final escape and a missing terminator. -/
theorem eat_left (s : Bits) : (WG.Valid.eat s).1.length ≤ s.length := by
  have := WG.Guard.eat_length s
  omega

theorem eat_right (s : Bits) : (WG.Valid.eat s).2.length ≤ s.length := by
  have := WG.Guard.eat_length s
  omega

theorem hop_length (r : Bits × Bits) (n : ℕ) :
    let v := WG.Valid.hop^[n] r
    v.1.length + v.2.length ≤ r.1.length + r.2.length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize WG.Valid.hop^[n] r = z at *
    dsimp only at *
    unfold WG.Valid.hop
    split
    · rename_i h
      have ne := (Bool.and_eq_true_iff.mp h).2
      have l : 0 < z.2.tail.length := by
        cases e : z.2.tail <;> simp [e] at ne ⊢
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_tail] at *
      omega
    · exact ih

private theorem bothBits {p q : ι → Bool}
    (a : F b x (fun i => [p i])) (c : F b x (fun i => [q i])) :
    F b x (fun i => [p i && q i]) :=
  (a.branch c (F.const a.src [false])).congr fun i => by cases p i <;> rfl

/-- Bounded extraction of one possibly malformed field. At each iteration
the length of the decoded prefix plus the unread length does not increase.
The clock is the original length and is independent of syntactic validity. -/
theorem F.eat (a : F b x u) :
    F b x (fun i => duo (WG.Valid.eat (u i)).1 (WG.Valid.eat (u i)).2) := by
  let N := fun i => (u i).length
  have v : F b x (fun i => WG.Valid.pack (WG.Valid.hop^[N i] ([],u i))) := by
    refine a.length.scan (s:=fun i k => WG.Valid.pack (WG.Valid.hop^[k] ([],u i)))
      ((F.const a.src []).pair a) ?_ ?_
    · refine Small.mono ((a.dst.sub (fun j : Ix N => j.val.1)).linear 2) ?_
      intro j
      have e := hop_length ([],u j.val.1) j.val.2
      simp only [WG.Valid.pack,duo,List.length_append,WG.Input.digits_len,List.length_nil] at *
      omega
    intro κ j k v _ _ _ z
    have flag := bothBits z.snd.head z.snd.tail.nonempty
    apply (flag.branch ((z.fst.append z.snd.tail.head).pair z.snd.tail.tail) z).congr
    intro i
    simp only [Function.iterate_succ_apply',WG.Valid.hop]
    split <;> rfl
  apply (v.fst.pair v.snd.tail).congr
  intro i
  exact congrArg WG.Valid.pack (WG.Valid.hop_ok (u i).length [] (u i) le_rfl)

theorem F.singleTrue (a : F b x u) :
    F b x (fun i => [WG.Valid.singletonT (u i)]) :=
  bothBits a.head a.tail.isEmpty

theorem F.singleFalse (a : F b x u) :
    F b x (fun i => [WG.Valid.singletonF (u i)]) := by
  have neg : F b x (fun i => [!(u i).headD false]) :=
    (a.head.branch (F.const a.src [false]) (F.const a.src [true])).congr
      fun i => by cases (u i).headD false <;> rfl
  exact bothBits (bothBits a.nonempty neg) a.tail.isEmpty

#print axioms eat_left
#print axioms eat_right
#print axioms hop_length
#print axioms F.eat
#print axioms F.singleTrue
#print axioms F.singleFalse
end FastLaw.TM
