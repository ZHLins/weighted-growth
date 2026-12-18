import ReadTape
import Signed
import Dimension

namespace FastLaw.TM

open WG.Tape WG.Gen WG.Input WG.Height
open WG.Bin (val)
variable {ι : Type} {b w : ι → ℕ} {x y : ι → Bits}

/-- Re-encode an arbitrary little-endian field at the requested width.
Multiplication by the word representing one also implements truncation. -/
theorem F.toFixed (a : F b x y) (cw : F b x (fun i => un (w i))) :
    F b x (fun i => fixed (w i) (val (y i))) := by
  refine ((cw.zconst 1).zabs.binaryProd a).congr fun i => ?_
  rw [fixed_length, fixed_val, Int.natAbs_one,
    ← fixed_mod (w i) (_ * _), Nat.mod_mul_mod, one_mul, fixed_mod]

theorem F.natCode {m : ι → ℕ} (a : F b x (fun i => fixed (w i) (m i))) :
    F b x (fun i => zcode (w i) (m i : ℤ)) := by
  refine ((F.const a.src [false]).append a).congr fun i => ?_
  simp [zcode]

private theorem canonical_abs (r : ℚ) :
    (WG.Raw.put r).p ++ (WG.Raw.put r).n = WG.Bin.digits r.num.natAbs := by
  unfold WG.Raw.put
  split <;> simp

private theorem canonical_sign (r : ℚ) :
    (!(WG.Raw.put r).n.isEmpty) = decide (r.num < 0) := by
  unfold WG.Raw.put
  split
  · rename_i h
    simp [not_lt_of_ge h]
  · rename_i h
    have neg := lt_of_not_ge h
    have ne : WG.Bin.digits r.num.natAbs ≠ [] := by
      intro e
      have z := WG.Bin.digits_val r.num.natAbs
      rw [e,val] at z
      omega
    simp [ne,neg]

theorem F.readRational {r : ι → ℚ}
    (cw : F b x (fun i => un (w i)))
    (p : F b x (fun i => (WG.Raw.put (r i)).p))
    (n : F b x (fun i => (WG.Raw.put (r i)).n))
    (q : F b x (fun i => (WG.Raw.put (r i)).d)) :
    F b x (fun i => zcode (w i) (r i).num) ∧
    F b x (fun i => fixed (w i) (r i).den) := by
  have abs := ((p.append n).congr (z:=fun i => WG.Bin.digits (r i).num.natAbs)
    (fun i => canonical_abs _)).toFixed cw
  constructor
  · refine (n.nonempty.append abs).congr fun i => ?_
    rw [canonical_sign,WG.Bin.digits_val]
    rfl
  · refine (q.toFixed cw).congr fun i => ?_
    have eq : (WG.Raw.put (r i)).d = WG.Bin.digits (r i).den := by
      unfold WG.Raw.put
      split <;> rfl
    rw [eq,WG.Bin.digits_val]

namespace Case

theorem payload : F credit bits body := decode.snd

theorem amount : F credit bits (fun i => un i.a) := by
  have a : F credit bits (fun i => encode i.d (canon i.A)) := payload
  exact (a.numRows dimBits).congr fun i => by simp [canon]

variable {j : ι → Case} {k : (i : ι) → Fin (j i).a}
  {p q : (i : ι) → Fin (j i).d}

theorem fields (input : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (idx : F (fun i => (j i).credit) x (fun i => un (k i).val)) (r : F (fun i => (j i).credit) x (fun i => un (p i).val))
    (c : F (fun i => (j i).credit) x (fun i => un (q i).val)) :
    let z := fun i => WG.Raw.put ((j i).A (k i) (p i) (q i))
    F (fun i => (j i).credit) x (fun i => (z i).p) ∧ F (fun i => (j i).credit) x (fun i => (z i).n) ∧ F (fun i => (j i).credit) x (fun i => (z i).d) := by
  let M := fun i (u : Fin (j i).a) (v t : Fin (j i).d) => WG.Raw.put ((j i).A u v t)
  exact F.matrixFields (M:=M) (p:=p) (q:=q) (j:=k)
    (payload.weaken j input) (dimBits.weaken j input) idx r c

theorem readEntry (input : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).credit) x (fun i => un (w i)))
    (idx : F (fun i => (j i).credit) x (fun i => un (k i).val))
    (r : F (fun i => (j i).credit) x (fun i => un (p i).val))
    (c : F (fun i => (j i).credit) x (fun i => un (q i).val)) :
    F (fun i => (j i).credit) x (fun i => zcode (w i) ((j i).A (k i) (p i) (q i)).num) ∧
    F (fun i => (j i).credit) x (fun i => fixed (w i) ((j i).A (k i) (p i) (q i)).den) := by
  obtain ⟨u,v,t⟩ := fields (j:=j) (k:=k) (p:=p) (q:=q) input idx r c
  exact cw.readRational u v t

#print axioms amount
#print axioms fields
#print axioms readEntry
#print axioms F.readRational
#print axioms F.toFixed
end Case
end FastLaw.TM
