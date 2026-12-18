import VSigned
import VUnary

namespace FastLaw.TM
open WG.Gen WG.Tape WG.Bin
variable {ι : Type} {b n w : ι → ℕ} {x u : ι → Bits}

theorem V.countFixed (cn : V b x (fun i => un (n i)))
    (cw : V b x (fun i => un (w i))) (le : ∀ i, n i < 2^(w i)) :
    V b x (fun i => fixed (w i) (n i)) := by
  have zero : V b x (fun i => fixed (w i) 0) :=
    cw.binaryZero.congr fun i => by simp [un]
  have one : V b x (fun i => fixed (w i) 1) :=
    (V.const cw.src [true]).toFixed cw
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
theorem V.fitsField (raw : V b x u) (cn : V b x (fun i => un (n i))) :
    V b x (fun i => [decide (val (u i) ≤ n i)]) := by
  let w := fun i => (u i).length + (n i + 1)
  have m := cn.add (n:=fun _ => 1) (V.const cn.src (un 1))
  have width : V b x (fun i => un (w i)) := raw.length.add m
  have q (i : ι) : n i + 1 < 2^(w i) :=
    lt_of_le_of_lt (Nat.le_add_left ..) Nat.lt_two_pow_self
  have small (i : ι) : val (u i) < 2^(w i) :=
    (val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  refine ((raw.toFixed width).binaryLess (m.countFixed width q) (fun _ => by simp)).congr ?_
  intro i
  simp only [fixed_exact (small i),fixed_exact (q i),Nat.lt_succ_iff]

theorem V.fieldUnary (a : V b x u) (size : Lin b (fun i => val (u i))) :
    V b x (fun i => un (val (u i))) :=
  a.trans ⟨a.dst,Space.pass Dim.decode a.dst.pack
    (((size.scale 120).add (Lin.scale a.dst 129)).add (Lin.num _ 11))
    (fun i => Dim.decode_bits (u i))⟩

theorem V.andBool {p q : ι → Bool} (a : V b x (fun i => [p i]))
    (c : V b x (fun i => [q i])) : V b x (fun i => [p i && q i]) :=
  (a.branch c (V.const a.src [false])).congr fun i => by cases p i <;> rfl


variable {m : ι → ℕ}

/-- Compute gcd in binary even when a unary result is requested. The
temporary precision and the final unary output are both linear. -/
theorem V.gcdNat (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    V b x (fun i => un (Nat.gcd (m i) (n i))) := by
  let width := fun i => m i + n i
  have work : V b x (fun i => un (width i)) := a.add c
  have ha (i : ι) : m i < 2^(width i) :=
    (Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self
  have hc (i : ι) : n i < 2^(width i) :=
    (Nat.le_add_left _ _).trans_lt Nat.lt_two_pow_self
  have room (i : ι) : Nat.gcd (m i) (n i) ≤ width i := by
    by_cases h : m i = 0
    · simp [h,width]
    · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h)).trans (Nat.le_add_right _ _)
  have g : V b x (fun i => fixed (width i) (Nat.gcd (m i) (n i))) := by
    refine ((a.countFixed work ha).binaryGcd (c.countFixed work hc) (fun i => by simp)).congr ?_
    intro i
    rw [fixed_exact (ha i), fixed_exact (hc i), fixed_length]
  have ex (i : ι) := fixed_exact ((room i).trans_lt Nat.lt_two_pow_self)
  refine (g.fieldUnary (work.dst.number.mono (fun i => ?_))).congr (fun i => by rw [ex i])
  rw [ex i]
  exact room i

theorem V.coprimeTotal (hm : V b x (fun i => un (m i))) :
    V b x (fun i => un (m i).totient) := by
  have size := hm.dst.number.sub (fun j : Ix m => j.val.1)
  have cap (j : Ix m) : coprimeCount (m j.val.1) j.val.2 ≤ m j.val.1 := by
    unfold coprimeCount
    exact (Finset.card_filter_le ..).trans ((Finset.card_range _).le.trans j.property.le)
  refine hm.scan (s := fun i k => un (coprimeCount (m i) k)) ?_
    (size.mono cap).unary ?_
  · simpa [coprimeCount] using (V.const hm.src (un 0))
  intro κ q j u _ he hj hy
  have hg := (hm.weaken q he).gcdNat hj
  have hc := hg.natEq (n := fun _ => 1) (V.const hg.src (un 1))
  apply (hc.branch (hy.add (n := fun _ => 1) (V.const hy.src (un 1))) hy).congr
  intro i
  simp only [coprimeStep,decide_eq_true_eq,apply_ite un]


#print axioms V.countFixed
#print axioms V.fitsField
#print axioms V.fieldUnary
#print axioms V.andBool
#print axioms V.gcdNat
#print axioms V.coprimeTotal
end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Bin

variable {ι : Type} {d w b z y : ι → ℕ} {x : ι → Bits}

theorem V.binaryLCM (a : V b x (fun i => fixed (w i) (z i)))
    (c : V b x (fun i => fixed (w i) (y i)))
    (r : ∀ i, z i < 2^w i) (s : ∀ i, y i < 2^w i)
    (p : ∀ i, z i*y i < 2^w i) :
    V b x (fun i => fixed (w i) (Nat.lcm (z i) (y i))) := by
  have g := a.binaryGcd c (fun _ => by simp)
  refine ((a.binaryProd c).binaryDiv g (fun _ => by simp)).congr fun i => ?_
  rw [gcd_exact _ _ (by simp), fixed_length, fixed_exact (r i), fixed_exact (s i),
    fixed_length, fixed_exact (p i), Nat.lcm]

/-- Compute the exponent in fixed binary precision. Only the dimension
and the small trial factors are enumerated in unary. -/
theorem V.binaryPeriod (dim : V b x (fun i => un (d i))) (hd : ∀ i, 0 < d i) :
    V b x (fun i => fixed (5*d i) (B (d i))) := by
  have cw := (V.const dim.src (un 5)).mul (m:=fun _ => 5) dim (dim.dst.number.scale 5)
  have top := (V.const dim.src (un 2)).mul (m:=fun _ => 2) dim (dim.dst.number.scale 2)
  refine top.scan (s:=fun i k => fixed (5*d i) (lcmWindow (d i) k)) ?_ ?_ ?_
  · simpa [lcmWindow,show val [true] = 1 from rfl] using (V.const dim.src [true]).toFixed cw
  · exact (cw.dst.number.sub (fun a : Ix (fun i => 2*d i) => a.val.1)).mono
      (fun _ => (fixed_length _ _).le)
  intro κ j k e hk orig cnt cur
  have next := cnt.add (n:=fun _ => 1) (V.const cnt.src (un 1))
  have h (i : κ) : k i + 1 < 2^(5*d (j i)) :=
    lt_of_le_of_lt (by have := hk i; omega) Nat.lt_two_pow_self
  have l := (next.countFixed (cw.weaken j orig) h).binaryLCM cur h
    (fun i => (window_le _ _).trans_lt (B_room _ (hd (j i))))
    (fun i => acc_room (hd _) (hk i))
  have branch := (dim.weaken j orig).natLt next.coprimeTotal
  refine (branch.branch cur l).congr fun i => ?_
  simp only [windowStep,decide_eq_true_eq,apply_ite (fixed _)]


#print axioms V.binaryLCM
#print axioms V.binaryPeriod
end FastLaw.TM
