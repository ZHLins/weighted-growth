import DivTape
import FixedBits
import Multiply

namespace FastLaw.TM

open WG.Tape WG.Input WG.Gen
open WG.Bin (val)

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem F.binaryProd (a : F b x u) (c : F b x v) :
    F b x (fun i => fixed (u i).length (val (u i) * val (v i))) := by
  refine (a.mulLow c).congr fun i => ?_
  exact (fixed_unique _ (Product.length (u i) (v i)) (Product.value _ _)).trans (fixed_mod _ _)

theorem F.binaryZero (a : F b x u) : F b x (fun i => fixed (u i).length 0) :=
  a.zeroBits.congr fun _ => (fixed_zero _).symm

private theorem invertBit (v : Bool) :
    Pass (grab 0 (fun c => pushAll 0 (digits [!c]))) [v] (digits [!v]) 10 :=
  Sub.grabPass (b:=v) (k:=fun c => pushAll 0 (digits [!c])) (literal (digits [!v]))

theorem F.binaryLess (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => [decide (val (u i) < val (v i))]) := by
  refine ⟨a.src,(a.both c).trans ⟨.seq Sub.cmp (grab 0 (fun z => pushAll 0 (digits [!z]))),
    _,(a.dst.linear 90).add (Small.num b 11),fun i => ?_⟩⟩
  have e : (!decide (val (v i) ≤ val (u i))) = decide (val (u i) < val (v i)) := by
    by_cases h : val (u i) < val (v i)
    · simp [h, Nat.not_le_of_gt h]
    · simp [h, Nat.le_of_not_lt h]
  have p := (Sub.cmpPass _ _ (len i)).thenDo (invertBit _)
  rw [e] at p
  exact p

theorem F.binaryEq (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => [decide (val (u i) = val (v i))]) := by
  have z := F.const a.src [false]
  have t := F.const a.src [true]
  have l := a.binaryLess c len
  have r := c.binaryLess a (fun i => (len i).symm)
  refine (l.branch z (r.branch z t)).congr fun i => ?_
  rcases lt_trichotomy (val (u i)) (val (v i)) with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne']

theorem F.binaryIsZero (a : F b x u) :
    F b x (fun i => [decide (val (u i) = 0)]) := by
  refine (a.binaryEq a.binaryZero (fun i => (fixed_length _ _).symm)).congr fun i => ?_
  rw [fixed_exact (by positivity : 0 < 2^(u i).length)]

/-- Saturating natural subtraction, including the zero-width case. -/
theorem F.binarySub (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => fixed (u i).length (val (u i) - val (v i))) := by
  have p : F b x (fun i => Sub.diff (u i) (v i)) :=
    a.bitScan c len Sub.rule false true
  refine ((a.binaryLess c len).branch a.binaryZero p).congr fun i => ?_
  by_cases h : val (u i) < val (v i)
  · simp [h,Nat.sub_eq_zero_of_le h.le]
  · simp only [decide_eq_true_eq,ite_eq_right h]
    exact fixed_unique _ (Sub.diff_length _ _) (Sub.diff_value _ _ (len i) (Nat.le_of_not_lt h))

private theorem F.divNonzero (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) (hd : ∀ i, 0 < val (v i)) :
    F b x (fun i => duo (fixed (u i).length (val (u i) / val (v i)))
      (fixed (u i).length (val (u i) % val (v i)))) := by
  let q := fun i => (Div.divide (u i) (v i)).1
  let r := fun i => (Div.divide (u i) (v i)).2
  have spec := fun i => Div.spec (u i) (v i) (len i) (hd i)
  have fq : Fits b q := Small.mono c.dst fun i => (spec i).1.le
  have fr : Fits b r := Small.mono c.dst fun i => (spec i).2.1.le
  have transfer : Raw b (fun i => digits (x i)) (fun i => digits (q i) ++ digits (r i)) :=
    (a.both c).trans ⟨Div.program,_,(Small.num b 1000).mul
      ((Small.add c.dst (Small.num b 1)).pow 2),fun i => Div.pass _ _ (len i) (hd i)⟩
  have quot : F b x q := by
    have h := transfer.trans ((Raw.drop fr).dipWord fq)
    exact ⟨a.src,by simpa only [List.append_nil] using h⟩
  have rem : F b x r :=
    ⟨a.src, transfer.trans ((Raw.drop fq).keep (fun i => digits (r i)))⟩
  refine (quot.pair rem).congr fun i => ?_
  obtain ⟨hq,hr,eq,er⟩ := spec i
  exact congrArg₂ duo (fixed_unique _ (hq.trans (len i).symm) eq)
    (fixed_unique _ (hr.trans (len i).symm) er)

/-- Total division follows the conventions of Nat, with quotient zero and
the numerator returned as remainder for a zero divisor. -/
theorem F.binaryDivMod (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => duo (fixed (u i).length (val (u i) / val (v i)))
      (fixed (u i).length (val (u i) % val (v i)))) := by
  apply c.binaryIsZero.ite
  · refine (a.binaryZero.pair a).sub Subtype.val |>.congr fun i => ?_
    have e := of_decide_eq_true i.property
    simp [duo,e]
  · refine (a.sub Subtype.val).divNonzero (c.sub Subtype.val) (fun i => len i) ?_
    intro i
    exact Nat.pos_of_ne_zero (of_decide_eq_false i.property)

theorem F.binaryDiv (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => fixed (u i).length (val (u i) / val (v i))) :=
  (a.binaryDivMod c len).fst

theorem F.binaryMod (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => fixed (u i).length (val (u i) % val (v i))) :=
  (a.binaryDivMod c len).snd

#print axioms F.binaryProd
#print axioms F.binaryLess
#print axioms F.binaryEq
#print axioms F.binaryIsZero
#print axioms F.binarySub
#print axioms F.binaryDivMod
#print axioms F.binaryDiv
#print axioms F.binaryMod

end FastLaw.TM
