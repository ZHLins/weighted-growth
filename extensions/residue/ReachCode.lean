import ReachSpace
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Fin

namespace FastLaw.Residue

variable {M : Type*} [Fintype M] {a : ℕ}

private def fields : Frame a M ↪ M × Fin (pairCount M+1) × Fin (a+1) × Fin 4 where
  toFun
    | .start X => (X,0,0,0)
    | .leaf X i => (X,0,i,1)
    | .scan X i => (X,i,0,2)
    | .right X i => (X,i.castSucc,0,3)
  inj' := by
    intro x y
    cases x <;> cases y <;> simp

private def together {X Y : Type*} {w v : ℕ}
    (p : X ↪ Fin (2^w)) (q : Y ↪ Fin (2^v)) : X × Y ↪ Fin (2^(w+v)) :=
  ((p.prodMap q).trans finProdFinEquiv.toEmbedding).trans
    (finCongr (Nat.pow_add 2 w v).symm).toEmbedding

private theorem pair_limit (N : ℕ) : N*N+1 ≤ 2^(N.size+N.size) := by
  rw [Nat.pow_add]
  exact Nat.mul_self_lt_mul_self_iff.mpr (Nat.lt_size_self N)

private def numeric (e : Fin (Fintype.card M) ≃ M) (a : ℕ) :
    Frame a M ↪ Fin (2^(frameBits a (Fintype.card M))) := by
  let N := Fintype.card M
  let x : M ↪ Fin (2^N.size) := e.symm.toEmbedding.trans (Fin.castLEEmb (Nat.lt_size_self N).le)
  let pairs : Fin (pairCount M+1) ↪ Fin (2^(N.size+N.size)) := Fin.castLEEmb (pair_limit N)
  let alphabet : Fin (a+1) ↪ Fin (2^a.size) := Fin.castLEEmb (Nat.lt_size_self a)
  let tag : Fin 4 ↪ Fin (2^2) := Function.Embedding.refl _
  have w : N.size + (N.size+N.size + (a.size + 2)) = frameBits a N := by
    unfold frameBits
    omega
  exact (fields.trans (together x (together pairs (together alphabet tag)))).trans
    (finCongr (congrArg (fun n => 2^n) w)).toEmbedding

private def bits (n : ℕ) : Fin (2^n) ↪ (Fin n → Bool) :=
  finFunctionFinEquiv.symm.toEmbedding.trans finTwoEquiv.toEmbedding.arrowCongrRight

/-- A target, pair counter including exhaustion, generator counter and
a control tag all fit simultaneously. -/
def frameCode (e : Fin (Fintype.card M) ≃ M) (a : ℕ) :
    Frame a M ↪ (Fin (frameBits a (Fintype.card M)) → Bool) :=
  (numeric e a).trans (bits _)

/-- A full array of frame slots with a cursor. Level is the initial
depth minus the slot number, so no per-frame depth register is required. -/
def stackCode (e : Fin (Fintype.card M) ≃ M) (a k : ℕ) :
    ((Fin (k+1) → Frame a M) × Fin (k+1)) ↪ (Fin (stackBits a (Fintype.card M) k) → Bool) := by
  let w := frameBits a (Fintype.card M)
  let slots : (Fin (k+1) → Frame a M) ↪ Fin (2^((k+1)*w)) :=
    ((numeric e a).arrowCongrRight.trans finFunctionFinEquiv.toEmbedding).trans
      (finCongr (by rw [← pow_mul,mul_comm w])).toEmbedding
  let cursor : Fin (k+1) ↪ Fin (2^k.size) := Fin.castLEEmb (Nat.lt_size_self k)
  exact (together slots cursor).trans (bits _)

theorem frameCode_injective (e : Fin (Fintype.card M) ≃ M) (a : ℕ) :
    Function.Injective (frameCode e a) := (frameCode e a).injective

theorem stackCode_injective (e : Fin (Fintype.card M) ≃ M) (a k : ℕ) :
    Function.Injective (stackCode e a k) := (stackCode e a k).injective

#print axioms frameCode_injective
#print axioms stackCode_injective

end FastLaw.Residue
