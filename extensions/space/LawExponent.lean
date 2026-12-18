import ModDecision

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Bin

variable {ι : Type} {d w b z y : ι → ℕ} {x : ι → Bits}

theorem F.binaryLCM (a : F b x (fun i => fixed (w i) (z i)))
    (c : F b x (fun i => fixed (w i) (y i)))
    (r : ∀ i, z i < 2^w i) (s : ∀ i, y i < 2^w i)
    (p : ∀ i, z i*y i < 2^w i) :
    F b x (fun i => fixed (w i) (Nat.lcm (z i) (y i))) := by
  have g := a.binaryGcd c (fun _ => by simp)
  refine ((a.binaryProd c).binaryDiv g (fun _ => by simp)).congr fun i => ?_
  rw [gcd_exact _ _ (by simp), fixed_length, fixed_exact (r i), fixed_exact (s i),
    fixed_length, fixed_exact (p i), Nat.lcm]

theorem B_room (d : ℕ) (hd : 0 < d) : B d < 2^(5*d) :=
  (B_tight d hd).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem acc_room {d k : ℕ} (hd : 0 < d) (hk : k < 2*d) :
    (k+1)*lcmWindow d k < 2^(5*d) := by
  calc
    _ ≤ (2*d)*2^(3*d-1) := Nat.mul_le_mul hk ((window_le d k).trans (B_tight d hd))
    _ ≤ 2^(2*d)*2^(3*d-1) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Compute the exponent in fixed binary precision. Only the dimension
and the small trial factors are enumerated in unary. -/
theorem F.binaryPeriod (dim : F b x (fun i => un (d i))) (hd : ∀ i, 0 < d i) :
    F b x (fun i => fixed (5*d i) (B (d i))) := by
  have cw := (F.const dim.src (un 5)).mul (m:=fun _ => 5) dim
  have top := (F.const dim.src (un 2)).mul (m:=fun _ => 2) dim
  refine top.scan (s:=fun i k => fixed (5*d i) (lcmWindow (d i) k)) ?_ ?_ ?_
  · simpa [lcmWindow,show val [true] = 1 from rfl] using (F.const dim.src [true]).toFixed cw
  · exact (cw.dst.number.sub (fun a : Ix (fun i => 2*d i) => a.val.1)).mono
      (fun _ => (fixed_length _ _).le)
  intro κ j k e hk orig cnt cur
  have next := cnt.add (n:=fun _ => 1) (F.const cnt.src (un 1))
  have h (i : κ) : k i + 1 < 2^(5*d (j i)) :=
    lt_of_le_of_lt (by have := hk i; omega) Nat.lt_two_pow_self
  have l := (next.countFixed (cw.weaken j orig) h).binaryLCM cur h
    (fun i => (window_le _ _).trans_lt (B_room _ (hd (j i))))
    (fun i => acc_room (hd _) (hk i))
  have branch := (dim.weaken j orig).natLt next.coprimeTotal
  refine (branch.branch cur l).congr fun i => ?_
  simp only [windowStep,decide_eq_true_eq,apply_ite (fixed _)]

#print axioms F.binaryLCM
#print axioms B_room
#print axioms acc_room
#print axioms F.binaryPeriod
end FastLaw.TM
