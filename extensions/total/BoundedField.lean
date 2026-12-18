import BodyCheck

namespace FastLaw.TM
open WG.Gen WG.Tape WG.Bin
variable {ι : Type} {b n w : ι → ℕ} {x u : ι → Bits}

theorem F.countFixed (cn : F b x (fun i => un (n i)))
    (cw : F b x (fun i => un (w i))) (le : ∀ i, n i < 2^(w i)) :
    F b x (fun i => fixed (w i) (n i)) := by
  have zero : F b x (fun i => fixed (w i) 0) :=
    cw.binaryZero.congr fun i => by simp [un]
  have one : F b x (fun i => fixed (w i) 1) :=
    (F.const cw.src [true]).toFixed cw
  refine cn.scan (s:=fun i k => fixed (w i) k) zero ?_ ?_
  · exact (cw.dst.number.sub (fun a : Ix n => a.val.1)).mono fun _ =>
      (fixed_length _ _).le
  intro κ j k v lt orig _ cur
  refine (cur.binaryAdd (one.weaken j orig) (fun _ => by simp)).congr fun i => ?_
  have h := lt i
  have L := le (j i)
  rw [fixed_length,fixed_exact (h.trans L),fixed_exact (show 1 < 2^(w (j i)) by omega)]

/-- Test the dimension while it is still a binary field. Only the length
of the field and the true input length are used to choose the width. -/
theorem F.fitsField (raw : F b x u) (cn : F b x (fun i => un (n i))) :
    F b x (fun i => [decide (val (u i) ≤ n i)]) := by
  let w := fun i => (u i).length + (n i + 1)
  have m := cn.add (n:=fun _ => 1) (F.const cn.src (un 1))
  have width : F b x (fun i => un (w i)) := raw.length.add m
  have q (i : ι) : n i + 1 < 2^(w i) :=
    lt_of_le_of_lt (Nat.le_add_left ..) Nat.lt_two_pow_self
  have small (i : ι) : val (u i) < 2^(w i) :=
    (val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  refine ((raw.toFixed width).binaryLess (m.countFixed width q) (fun _ => by simp)).congr ?_
  intro i
  simp only [fixed_exact (small i),fixed_exact (q i),Nat.lt_succ_iff]

theorem F.fieldUnary (a : F b x u) (size : Small b (fun i => val (u i))) :
    F b x (fun i => un (val (u i))) :=
  a.trans ⟨a.dst,Dim.decode,_,(((Small.num b 120).mul size).add
    ((Small.num b 129).mul a.dst)).add (Small.num _ 11),fun i => Dim.decode_bits (u i)⟩

theorem F.andBool {p q : ι → Bool} (a : F b x (fun i => [p i]))
    (c : F b x (fun i => [q i])) : F b x (fun i => [p i && q i]) :=
  (a.branch c (F.const a.src [false])).congr fun i => by cases p i <;> rfl

def header (z : Bits) := (WG.Valid.eat (z ++ [true])).1
def dimField (z : Bits) := val (header z)

theorem F.header (a : F b x u) : F b x (fun i => TM.header (u i)) :=
  (a.append (F.const a.src [true])).eat.fst

theorem F.validateSmall (a : F b x u) (size : Small b (fun i => dimField (u i))) :
    F b x (fun i => [WG.Valid.valid (u i)]) := by
  have w := (a.append (F.const a.src [true])).eat.snd.eat
  have d := a.header.fieldUnary size
  have pos := (F.const a.src (un 0)).natLt (m:=fun _ => 0) d
  exact ((w.snd.singleTrue.andBool a.header.trimCheck).andBool pos).andBool
    (d.bodyCheck w.fst)

#print axioms F.countFixed
#print axioms F.fitsField
#print axioms F.fieldUnary
#print axioms F.validateSmall
end FastLaw.TM
