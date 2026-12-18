import VBinDiv
import VBinSub
import VScan

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input
open WG.Bin (val)

namespace Product
variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem advanceV {r : ι → State} (h : V b x (fun i => encode (r i)))
    (same : ∀ i, (r i).acc.length = (r i).shift.length) :
    V b x (fun i => encode (next (r i))) := by
  unfold encode at h
  have acc := h.fst
  have shift := h.snd.fst
  have rem := h.snd.snd
  exact (rem.head.branch (acc.modAdd shift same) acc).pair
    ((shift.modAdd shift (fun _ => rfl)).pair rem.tail)

theorem small_stateV (a : Sized b u) (c : Sized b v) :
    Sized (subB b (fun i => (v i).length))
      (fun j => encode (run (u j.val.1) (v j.val.1) j.val.2)) := by
  let n := fun i => (v i).length
  have left := a.sub (fun j : Ix n => j.val.1)
  have right := c.sub (fun j : Ix n => j.val.1)
  apply Sized.duo
  · exact Lin.mono left (fun _ => (widths ..).1.le)
  apply Sized.duo
  · exact Lin.mono left (fun _ => (widths ..).2.1.le)
  exact Lin.mono right (fun _ => (widths ..).2.2.le.trans (Nat.sub_le _ _))

end Product

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem V.mulLow (a : V b x u) (c : V b x v) :
    V b x (fun i => Product.low (u i) (v i)) := by
  let s := fun i k => Product.encode (Product.run (u i) (v i) k)
  have start : V b x (fun i => s i 0) := a.zeroBits.pair (a.pair c)
  have finish : V b x (fun i => s i (v i).length) := by
    refine c.length.scan (s := s) start (Product.small_stateV a.dst c.dst) ?_
    intro κ j k z _ _ _ state
    apply Product.advanceV (r := fun i => Product.run (u (j i)) (v (j i)) (k i)) state
    intro i
    obtain ⟨l, r, _⟩ := Product.widths (u (j i)) (v (j i)) (k i)
    exact l.trans r.symm
  unfold s Product.encode at finish
  exact finish.fst

theorem V.binaryMul (a : V b x u) (c : V b x v) (_len : ∀ i, (u i).length = (v i).length) :
    ∃ z, V b x z ∧ ∀ i, (z i).length = (u i).length ∧
      val (z i) = (val (u i) * val (v i)) % 2^(u i).length :=
  ⟨_, a.mulLow c, fun _ => ⟨Product.length _ _, Product.value _ _⟩⟩

/-- Zero extension before the scan preserves the entire product. -/
theorem V.mulFull (a : V b x u) (c : V b x v) :
    V b x (fun i => Product.full (u i) (v i)) :=
  (a.append c.zeroBits).mulLow c

theorem V.binaryProd (a : V b x u) (c : V b x v) :
    V b x (fun i => fixed (u i).length (val (u i) * val (v i))) := by
  refine (a.mulLow c).congr fun i => ?_
  exact (fixed_unique _ (Product.length (u i) (v i)) (Product.value _ _)).trans (fixed_mod _ _)

private theorem V.divNonzero (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) (hd : ∀ i, 0 < val (v i)) :
    V b x (fun i => duo (fixed (u i).length (val (u i) / val (v i)))
      (fixed (u i).length (val (u i) % val (v i)))) := by
  let q := fun i => (Div.divide (u i) (v i)).1
  let r := fun i => (Div.divide (u i) (v i)).2
  have spec := fun i => Div.spec (u i) (v i) (len i) (hd i)
  have fq : Sized b q := Lin.mono c.dst fun i => (spec i).1.le
  have fr : Sized b r := Lin.mono c.dst fun i => (spec i).2.1.le
  have transfer : Space b (fun i => digits (x i)) (fun i => digits (q i) ++ digits (r i)) :=
    by
      apply (a.both c).trans
      obtain ⟨k,h⟩ := c.dst.linear 510
      exact ⟨k,Div.program,fun i t =>
        (Div.Tight.bounded _ _ t (len i) (hd i)).mono (Nat.add_le_add_right (h i) _)⟩
  have quot : V b x q := by
    have h := transfer.trans ((Space.drop fr).dipWord fq)
    exact ⟨a.src,by simpa only [List.append_nil] using h⟩
  have rem : V b x r :=
    ⟨a.src, transfer.trans ((Space.drop fq).keep fr.pack)⟩
  refine (quot.pair rem).congr fun i => ?_
  obtain ⟨hq,hr,eq,er⟩ := spec i
  exact congrArg₂ duo (fixed_unique _ (hq.trans (len i).symm) eq)
    (fixed_unique _ (hr.trans (len i).symm) er)

/-- Total division follows the conventions of Nat, with quotient zero and
the numerator returned as remainder for a zero divisor. -/
theorem V.binaryDivMod (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => duo (fixed (u i).length (val (u i) / val (v i)))
      (fixed (u i).length (val (u i) % val (v i)))) := by
  apply c.binaryIsZero.ite
  · refine (a.binaryZero.pair a).sub Subtype.val |>.congr fun i => ?_
    have e := of_decide_eq_true i.property
    simp [duo,e]
  · refine (a.sub Subtype.val).divNonzero (c.sub Subtype.val) (fun i => len i) ?_
    intro i
    exact Nat.pos_of_ne_zero (of_decide_eq_false i.property)

theorem V.binaryDiv (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => fixed (u i).length (val (u i) / val (v i))) :=
  (a.binaryDivMod c len).fst

theorem V.binaryMod (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => fixed (u i).length (val (u i) % val (v i))) :=
  (a.binaryDivMod c len).snd


#print axioms Product.advanceV
#print axioms Product.small_stateV
#print axioms V.mulLow
#print axioms V.mulFull
#print axioms V.binaryProd
#print axioms V.binaryDivMod
#print axioms V.binaryDiv
#print axioms V.binaryMod
end FastLaw.TM
