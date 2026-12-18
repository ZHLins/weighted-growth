import Pairing
import AddTape

namespace FastLaw.TM
open WG.Tape

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

/-- Simultaneous fixed-width scan carrying one bit of state. -/
theorem F.bitScan (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) (rule : Add.Rule) (keep cin : Bool) :
    F b x (fun i => Add.out rule keep cin (u i) (v i)) :=
  ⟨a.src, (a.both c).trans ⟨Add.scan rule keep cin, _, a.dst.linear 50,
    fun i => Add.scanPass rule keep cin _ _ (len i)⟩⟩

theorem F.modAdd (a : F b x u) (c : F b x v) (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => Add.sum false false (u i) (v i)) :=
  a.bitScan c len Add.adder false false

theorem F.replicateBit (a : F b x u) (z : Bool) :
    F b x (fun i => List.replicate (u i).length z) := by
  refine (a.bitScan a (fun _ => rfl) (fun _ _ _ => (z,false)) false false).congr ?_
  intro i
  induction u i with
  | nil => rfl
  | cons c w ih => rw [Add.out_cons, List.length_cons, List.replicate_succ, ih]

theorem F.length (a : F b x u) : F b x (fun i => WG.Gen.un (u i).length) :=
  a.replicateBit true

theorem F.zeroBits (a : F b x u) : F b x (fun i => List.replicate (u i).length false) :=
  a.replicateBit false

#print axioms F.bitScan
#print axioms F.modAdd
#print axioms F.replicateBit
#print axioms F.length
#print axioms F.zeroBits
end FastLaw.TM
