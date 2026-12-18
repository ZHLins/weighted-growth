import BinTape

namespace FastLaw.TM

open WG.Tape WG.Gen
open WG.Bin (val)
open FastLaw.Division

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

namespace Gcd

def packet (w : ℕ) (p : ℕ × ℕ) : Bits := duo (fixed w p.1) (fixed w p.2)

theorem advance {w : ι → ℕ} {p : ι → ℕ × ℕ}
    (a : F b x (fun i => packet (w i) (p i)))
    (fit : ∀ i, (p i).1 < 2^(w i) ∧ (p i).2 < 2^(w i)) :
    F b x (fun i => packet (w i) (euclidStep (p i))) := by
  unfold packet duo at a
  have l := a.fst
  have r := a.snd
  have rem := l.binaryMod r (fun i => by simp)
  refine (r.binaryIsZero.branch a (r.pair rem)).congr fun i => ?_
  simp only [fixed_length,fixed_exact (fit i).1,fixed_exact (fit i).2,decide_eq_true_eq,
    euclidStep,packet,duo]
  split <;> rfl

theorem width (u v : Bits) (len : u.length = v.length) (k : ℕ) :
    (euclid (val u) (val v) k).1 < 2^u.length ∧ (euclid (val u) (val v) k).2 < 2^u.length := by
  have lim := max_lt (WG.Bin.val_lt u)
    (show val v < 2^u.length by rw [len]; exact WG.Bin.val_lt v)
  have e := euclid_bound (val u) (val v) k
  exact ⟨e.1.trans_lt lim,e.2.trans_lt lim⟩

theorem run (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => packet (u i).length
      (euclid (val (u i)) (val (v i)) (2*(u i).length))) := by
  let n := fun i => 2*(u i).length
  let s := fun i k => packet (u i).length (euclid (val (u i)) (val (v i)) k)
  have count : F b x (fun i => un (n i)) :=
    (a.length.add a.length).congr fun i => by simp [n,two_mul]
  have init : F b x (fun i => s i 0) := by
    refine (a.pair c).congr fun i => ?_
    change duo (u i) (v i) = duo (fixed (u i).length (val (u i))) (fixed (u i).length (val (v i)))
    rw [fixed_self,len i,fixed_self]
  have size : Fits (subB b n) (fun j => s j.val.1 j.val.2) := by
    have lim := a.dst.sub (fun j : Ix n => j.val.1)
    apply Fits.duo
    · exact Small.mono lim fun _ => (fixed_length _ _).le
    · exact Small.mono lim fun _ => (fixed_length _ _).le
  refine count.scan (s:=s) init size ?_
  intro κ j k z _ _ _ state
  exact advance (w:=fun i => (u (j i)).length)
    (p:=fun i => euclid (val (u (j i))) (val (v (j i))) (k i)) state
    (fun i => width _ _ (len (j i)) (k i))

end Gcd

/-- Fixed program, including the cases of zero operands and width zero.
The clock is obtained from the input word itself. -/
theorem F.binaryGcd (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => fixed (u i).length (Nat.gcd (val (u i)) (val (v i)))) := by
  have r := Gcd.run a c len
  unfold Gcd.packet duo at r
  refine r.fst.congr fun i => ?_
  have hv : val (v i) < 2^(u i).length := by rw [len i]; exact WG.Bin.val_lt _
  rw [euclid_gcd hv]

theorem gcd_exact (u v : Bits) (len : u.length = v.length) :
    val (fixed u.length (Nat.gcd (val u) (val v))) = Nat.gcd (val u) (val v) := by
  have hv : val v < 2^u.length := by rw [len]; exact WG.Bin.val_lt _
  have lim := (Gcd.width u v len (2*u.length)).1
  rw [euclid_gcd hv] at lim
  exact fixed_exact lim

#print axioms Gcd.advance
#print axioms Gcd.width
#print axioms Gcd.run
#print axioms F.binaryGcd
#print axioms gcd_exact

end FastLaw.TM
