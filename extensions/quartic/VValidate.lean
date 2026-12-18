import VExponent
import Thin

namespace FastLaw.TM
open WG.Tape WG.Gen
variable {ι : Type} {b : ι → ℕ} {x u : ι → Bits}

/-- Bounded extraction of one possibly malformed field. At each iteration
the length of the decoded prefix plus the unread length does not increase.
The clock is the original length and is independent of syntactic validity. -/
theorem V.eat (a : V b x u) :
    V b x (fun i => duo (WG.Valid.eat (u i)).1 (WG.Valid.eat (u i)).2) := by
  let N := fun i => (u i).length
  have v : V b x (fun i => WG.Valid.pack (WG.Valid.hop^[N i] ([],u i))) := by
    refine a.length.scan (s:=fun i k => WG.Valid.pack (WG.Valid.hop^[k] ([],u i)))
      ((V.const a.src []).pair a) ?_ ?_
    · refine Lin.mono ((a.dst.sub (fun j : Ix N => j.val.1)).linear 2) ?_
      intro j
      have e := hop_length ([],u j.val.1) j.val.2
      simp only [WG.Valid.pack,duo,List.length_append,WG.Input.digits_len,List.length_nil] at *
      omega
    intro κ j k v _ _ _ z
    have flag := V.andBool z.snd.head z.snd.tail.nonempty
    apply (flag.branch ((z.fst.append z.snd.tail.head).pair z.snd.tail.tail) z).congr
    intro i
    simp only [Function.iterate_succ_apply',WG.Valid.hop]
    split <;> rfl
  apply (v.fst.pair v.snd.tail).congr
  intro i
  exact congrArg WG.Valid.pack (WG.Valid.hop_ok (u i).length [] (u i) le_rfl)

theorem V.singleTrue (a : V b x u) :
    V b x (fun i => [WG.Valid.singletonT (u i)]) :=
  V.andBool a.head a.tail.isEmpty

theorem V.singleFalse (a : V b x u) :
    V b x (fun i => [WG.Valid.singletonF (u i)]) := by
  have neg : V b x (fun i => [!(u i).headD false]) :=
    (a.head.branch (V.const a.src [false]) (V.const a.src [true])).congr
      fun i => by cases (u i).headD false <;> rfl
  exact V.andBool (V.andBool a.nonempty neg) a.tail.isEmpty

#print axioms V.eat
#print axioms V.singleTrue
#print axioms V.singleFalse
end FastLaw.TM

namespace FastLaw.TM

open WG.Tape WG.Gen
open WG.Bin (val)
variable {ι : Type} {b : ι → ℕ} {x u v t : ι → Bits} {p q : ι → Bool}

private theorem orFlag (a : V b x (fun i => [p i])) (c : V b x (fun i => [q i])) :
    V b x (fun i => [p i || q i]) :=
  (a.branch (V.const a.src [true]) c).congr fun i => by cases p i <;> rfl

private theorem notFlag (a : V b x (fun i => [p i])) :
    V b x (fun i => [!(p i)]) :=
  (a.branch (V.const a.src [false]) (V.const a.src [true])).congr fun i => by
    cases p i <;> rfl

private theorem threshold (n : ℕ) :
    val (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,WG.Bin.val_low,ih,pow_succ']

/-- All fields are allowed, including the empty word and arbitrarily many
redundant high zeros. One extra bit also covers the empty-word threshold. -/
theorem V.trimCheck (a : V b x u) : V b x (fun i => [WG.Valid.trim (u i)]) := by
  have one := V.const a.src (un 1)
  have width := a.length.add (n:=fun _ => 1) one
  have k := a.length.minus (n:=fun _ => 1) one
  have low : V b x (fun i => List.replicate ((u i).length-1) false) :=
    k.zeroBits.congr fun i => by simp [un]
  have cmp := (a.toFixed width).binaryLess
    ((low.append (V.const a.src [true])).toFixed width) (fun _ => by simp)
  have correct : V b x (fun i => [decide (val (u i) < 2^((u i).length-1))]) := by
    refine cmp.congr fun i => ?_
    have left : val (u i) < 2^((u i).length+1) :=
      (WG.Bin.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have right : (2:ℕ)^((u i).length-1) < 2^((u i).length+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rw [threshold,fixed_exact left,fixed_exact right]
  exact orFlag a.isEmpty (notFlag correct)

private theorem room (u v t : Bits) :
    let w := u.length + v.length + t.length + 1
    val u < 2^w ∧ val v < 2^w ∧ val t < 2^w ∧ val u + val v < 2^w ∧ 1 < 2^w := by
  intro w
  let n := u.length + v.length + t.length
  have l : val u < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have r : val v < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have d : val t < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  rw [show w = n+1 from rfl,pow_succ]
  omega

private theorem arithmeticFlags (a : V b x u) (c : V b x v) (e : V b x t) :
    V b x (fun i => [decide (0 < val (t i))]) ∧
    V b x (fun i => [decide (Nat.gcd (val (u i) + val (v i)) (val (t i)) = 1)]) := by
  let w := fun i => (u i).length + (v i).length + (t i).length + 1
  have width : V b x (fun i => un (w i)) :=
    ((a.length.add c.length).add e.length).add (n:=fun _ => 1) (V.const a.src (un 1))
  have fit := fun i => room (u i) (v i) (t i)
  have den := e.toFixed width
  have num : V b x (fun i => fixed (w i) (val (u i) + val (v i))) := by
    refine ((a.toFixed width).binaryAdd (c.toFixed width) (fun _ => by simp)).congr fun i => ?_
    rw [fixed_length,fixed_exact (fit i).1,fixed_exact (fit i).2.1]
  have g := num.binaryGcd den (fun _ => by simp)
  have one : V b x (fun i => fixed (w i) 1) := (width.zconst 1).zabs
  constructor
  · refine (notFlag den.binaryIsZero).congr fun i => ?_
    rw [fixed_exact (fit i).2.2.1]
    cases val (t i) <;> simp
  · refine (g.binaryEq one (fun _ => by simp)).congr fun i => ?_
    rw [gcd_exact _ _ (by simp),fixed_exact (fit i).2.2.2.1,
      fixed_exact (fit i).2.2.1,fixed_exact (fit i).2.2.2.2]

/-- Total check on three arbitrary bit lists. The two numerator channels
may both be empty (zero), but may not both be nonempty. The magnitude sum
is evaluated at a width sufficient even when both channels are occupied. -/
theorem V.goodCheck (a : V b x u) (c : V b x v) (e : V b x t) :
    V b x (fun i => [WG.Valid.good (u i) (v i) (t i)]) := by
  have fields := V.andBool (V.andBool a.trimCheck c.trimCheck) e.trimCheck
  have sign := orFlag a.isEmpty c.isEmpty
  obtain ⟨pos,reduced⟩ := arithmeticFlags a c e
  exact V.andBool (V.andBool (V.andBool fields sign) pos) reduced

#print axioms V.trimCheck
#print axioms V.goodCheck
end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Gen

variable {ι : Type} {b d n : ι → ℕ} {x u : ι → Bits}

theorem V.iterateCursor (count : V b x (fun i => un (n i))) (a : V b x u)
    (f : ι → Bits → Bits) (le : ∀ i s, (f i s).length ≤ s.length)
    (step : ∀ {κ : Type} (j : κ → ι) {z v : κ → Bits},
      V (fun i => b (j i)) z (fun i => x (j i)) →
      V (fun i => b (j i)) z v →
      V (fun i => b (j i)) z (fun i => f (j i) (v i))) :
    V b x (fun i => (f i)^[n i] (u i)) := by
  refine count.scan (s := fun i k => (f i)^[k] (u i)) a ?_ ?_
  · exact Lin.mono (a.dst.sub (fun j : Ix n => j.val.1))
      (fun j => cursor_bound (le j.val.1) j.val.2 _)
  intro κ j k z _ src _ state
  exact (step j src state).congr fun i => (Function.iterate_succ_apply' _ _ _).symm

theorem V.consumeQ (a : V b x u) : V b x (fun i => WG.Valid.takeQ (u i)) := by
  have p := a.eat
  have m := p.snd.eat
  have den := m.snd.eat
  exact (p.fst.goodCheck m.fst den.fst).branch den.snd (V.const a.src [])

/-- Each matrix consumes exactly d² scalar slots. With an invalid input the
remaining cursor may become empty, or stop advancing. Both loops remain
bounded, independently of any successful decoding. -/
theorem V.bodyCheck (d0 : V b x (fun i => un (d i))) (a : V b x u) :
    V b x (fun i => [WG.Valid.checkBody (d i) (u i)]) := by
  have rows : V b x (fun i => (WG.Valid.advance (d i))^[(u i).length] (u i)) := by
    refine a.length.iterateCursor a (fun i => WG.Valid.advance (d i))
      (fun i => Body.advance_bound (d i)) ?_
    intro κ j z v src pos
    -- Keep two d-step clocks instead of writing d² unary marks.
    have count := d0.weaken j src
    have next := count.iterateCursor pos.tail (fun i => WG.Valid.takeQ^[d (j i)])
      (fun _ s => cursor_bound Body.takeQ_bound _ s) (by
        intro σ l r w orig cur
        exact (count.weaken l orig).iterateCursor cur (fun _ => WG.Valid.takeQ)
          (fun _ => Body.takeQ_bound) (by intro ρ m y t _ c; exact c.consumeQ))
    exact (pos.head.branch next pos).congr fun i => by rw [WG.Valid.advance, WG.Valid.consume]
  refine (a.head.branch rows.singleFalse (V.const a.src [false])).congr fun i => ?_
  unfold WG.Valid.checkBody
  cases (u i).headD false <;> rfl

theorem V.header (a : V b x u) : V b x (fun i => TM.header (u i)) :=
  (a.append (V.const a.src [true])).eat.fst

theorem V.validateSmall (a : V b x u) (size : Lin b (fun i => dimField (u i))) :
    V b x (fun i => [WG.Valid.valid (u i)]) := by
  have w := (a.append (V.const a.src [true])).eat.snd.eat
  have d := a.header.fieldUnary size
  have pos := (V.const a.src (un 0)).natLt (m:=fun _ => 0) d
  exact ((w.snd.singleTrue.andBool a.header.trimCheck).andBool pos).andBool
    (d.bodyCheck w.fst)


#print axioms V.iterateCursor
#print axioms V.consumeQ
#print axioms V.bodyCheck
#print axioms V.header
#print axioms V.validateSmall
end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Valid

theorem V.validate {ι : Type} {b : ι → ℕ} {x u : ι → Bits} (a : V b x u) :
    V b x (fun i => [valid (u i)]) := by
  have test : V b x (fun i => [decide (dimField (u i) ≤ (u i).length)]) :=
    a.header.fitsField a.length
  apply test.ite
  · let I := {i // decide (dimField (u i) ≤ (u i).length) = true}
    have sub := a.sub (fun i : I => i.val)
    exact sub.validateSmall (Lin.mono sub.dst fun i => of_decide_eq_true i.property)
  · let I := {i // decide (dimField (u i) ≤ (u i).length) = false}
    apply (V.const (a.src.sub (fun i : I => i.val)) [false]).congr
    intro i
    have h : ¬ dimField (u i.val) ≤ (u i.val).length := of_decide_eq_false i.property
    exact congrArg (fun r => [r]) (Bool.eq_false_iff.mpr (fun e => h (dimField_le _ e))).symm

theorem validate_linear : V List.length (id : Bits → Bits) (fun z => [valid z]) :=
  (V.refl (show Sized List.length (id : Bits → Bits) from Lin.self _)).validate


theorem validate_fourth : V fourth (id : Bits → Bits) (fun z => [valid z]) := by
  apply (V.refl _).validate
  apply (Lin.self fourth).mono
  intro z
  exact (Nat.le_succ z.length).trans (Nat.le_self_pow (by decide) _)

#print axioms V.validate
#print axioms validate_linear
#print axioms validate_fourth
end FastLaw.TM
