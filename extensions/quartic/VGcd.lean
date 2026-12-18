import VBin

namespace FastLaw.TM

open WG.Tape WG.Gen
open WG.Bin (val)
open FastLaw.Division

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

namespace Gcd

theorem advanceV {w : ι → ℕ} {p : ι → ℕ × ℕ}
    (a : V b x (fun i => packet (w i) (p i)))
    (fit : ∀ i, (p i).1 < 2^(w i) ∧ (p i).2 < 2^(w i)) :
    V b x (fun i => packet (w i) (euclidStep (p i))) := by
  unfold packet duo at a
  have l := a.fst
  have r := a.snd
  have rem := l.binaryMod r (fun i => by simp)
  refine (r.binaryIsZero.branch a (r.pair rem)).congr fun i => ?_
  simp only [fixed_length,fixed_exact (fit i).1,fixed_exact (fit i).2,decide_eq_true_eq,
    euclidStep,packet,duo]
  split <;> rfl

theorem runV (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => packet (u i).length
      (euclid (val (u i)) (val (v i)) (2*(u i).length))) := by
  let n := fun i => 2*(u i).length
  let s := fun i k => packet (u i).length (euclid (val (u i)) (val (v i)) k)
  have count : V b x (fun i => un (n i)) :=
    (a.length.add a.length).congr fun i => by simp [n,two_mul]
  have init : V b x (fun i => s i 0) := by
    refine (a.pair c).congr fun i => ?_
    change duo (u i) (v i) = duo (fixed (u i).length (val (u i))) (fixed (u i).length (val (v i)))
    rw [fixed_self,len i,fixed_self]
  have size : Sized (subB b n) (fun j => s j.val.1 j.val.2) := by
    have lim := a.dst.sub (fun j : Ix n => j.val.1)
    apply Sized.duo
    · exact Lin.mono lim fun _ => (fixed_length _ _).le
    · exact Lin.mono lim fun _ => (fixed_length _ _).le
  refine count.scan (s:=s) init size ?_
  intro κ j k z _ _ _ state
  exact advanceV (w:=fun i => (u (j i)).length)
    (p:=fun i => euclid (val (u (j i))) (val (v (j i))) (k i)) state
    (fun i => width _ _ (len (j i)) (k i))

end Gcd

/-- Fixed program, including the cases of zero operands and width zero.
The clock is obtained from the input word itself. -/
theorem V.binaryGcd (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => fixed (u i).length (Nat.gcd (val (u i)) (val (v i)))) := by
  have r := Gcd.runV a c len
  unfold Gcd.packet duo at r
  refine r.fst.congr fun i => ?_
  have hv : val (v i) < 2^(u i).length := by rw [len i]; exact WG.Bin.val_lt _
  rw [euclid_gcd hv]


#print axioms Gcd.advanceV
#print axioms Gcd.runV
#print axioms V.binaryGcd
end FastLaw.TM
