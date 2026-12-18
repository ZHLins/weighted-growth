import CombinedSpace
import ReachCode

/-!
A single fixed-width code for charged data, including the current modulus.
The matrix and frame types vary with that modulus. The encoding is a
mathematical injection, with no bound here for a machine computing it.
-/
namespace FastLaw.Residue
open Hom (Mat)
open TM (Case)

private def joinFields {X Y : Type} {u v : ℕ}
    (f : X ↪ Fin (2^u)) (g : Y ↪ Fin (2^v)) : X × Y ↪ Fin (2^(u+v)) :=
  ((f.prodMap g).trans finProdFinEquiv.toEmbedding).trans
    (finCongr (Nat.pow_add 2 u v).symm).toEmbedding

private def repeated {X : Type} {w : ℕ} (n : ℕ) (e : X ↪ Fin (2^w)) :
    (Fin n → X) ↪ Fin (2^(n*w)) :=
  (e.arrowCongrRight.trans finFunctionFinEquiv.toEmbedding).trans
    (finCongr (by rw [← pow_mul, Nat.mul_comm])).toEmbedding

private def toOrdinal (w : ℕ) : (Fin w → Bool) ↪ Fin (2^w) :=
  finTwoEquiv.symm.toEmbedding.arrowCongrRight.trans finFunctionFinEquiv.toEmbedding

private def asString (w : ℕ) : Fin (2^w) ↪ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.toEmbedding.trans finTwoEquiv.toEmbedding.arrowCongrRight

abbrev Modulus (i : Case) := {m : ℕ // 2 ≤ m ∧ m ≤ limit i}

private theorem modulus_ne (i : Case) (r : Modulus i) : r.val ≠ 0 :=
  (lt_of_lt_of_le (by decide : 0 < 2) r.property.1).ne'

/-- A full array of stack frames and its cursor, four registers and two
independent outer counters, each with its own exhaustion marker. -/
def Payload (i : Case) (r : Modulus i) : Type :=
  let _ : NeZero r.val := ⟨modulus_ne i r⟩
  let M := Mat (ZMod r.val) i.d
  ((Fin (6*i.d^3+1) → Frame i.a M) × Fin (6*i.d^3+1)) ×
    (Fin 4 → M) × (Fin 2 → Fin (Fintype.card M+1))

private noncomputable def encodePayload (i : Case) (r : Modulus i) :
    Payload i r ↪ Fin (2^(19*(i.bits.length+1)^4 - (limit i).size)) := by
  let _ : NeZero r.val := ⟨modulus_ne i r⟩
  let M := Mat (ZMod r.val) i.d
  let N := Fintype.card M
  let st := (stackCode (index i.d r.val).symm i.a (6*i.d^3)).trans (toOrdinal _)
  let mat : M ↪ Fin (2^(i.d^2*r.val.size)) :=
    (index i.d r.val).toEmbedding.trans (Fin.castLEEmb
      (Nat.size_le.mp (matrix_index_size i.d r.val i.hd)).le)
  let scan : Fin (N+1) ↪ Fin (2^N.size) := Fin.castLEEmb (Nat.lt_size_self N)
  let fields := joinFields st (joinFields (repeated 4 mat) (repeated 2 scan))
  refine fields.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) ?_))
  have up := programme_size i r.property.2
  unfold programmeBits outerBits at up
  dsimp only [N, M]
  omega

def Snapshot (i : Case) := Σ r : Modulus i, Payload i r

private noncomputable def splitFields (i : Case) :
    Snapshot i ↪ Fin (2^(limit i).size) × Fin (2^(19*(i.bits.length+1)^4 - (limit i).size)) where
  toFun x := (⟨x.1.val, x.1.property.2.trans_lt (Nat.lt_size_self _)⟩, encodePayload i x.1 x.2)
  inj' := by
    rintro ⟨r,x⟩ ⟨t,y⟩ eq
    have h : r = t := Subtype.ext (congrArg (fun p => p.1.val) eq)
    subst t
    have hx : x = y := (encodePayload i r).injective (congrArg Prod.snd eq)
    subst y
    rfl

/-- The same output type works for every admissible modulus. -/
noncomputable def snapshotCode (i : Case) : Snapshot i ↪ (Fin (19*(i.bits.length+1)^4) → Bool) := by
  let combined := joinFields (Function.Embedding.refl (Fin (2^(limit i).size)))
    (Function.Embedding.refl (Fin (2^(19*(i.bits.length+1)^4 - (limit i).size))))
  refine ((splitFields i).trans combined).trans
    ((Fin.castLEEmb (Nat.pow_le_pow_right (by decide) ?_)).trans (asString _))
  have upper := programme_size i (show 2 ≤ limit i by unfold limit; omega)
  unfold programmeBits outerBits at upper
  omega

theorem snapshot_injective (i : Case) : Function.Injective (snapshotCode i) :=
  (snapshotCode i).injective

#print axioms snapshot_injective
end FastLaw.Residue
