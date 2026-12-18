import VParam

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen Hom

/-- Only the generator test decodes the target in the wider precision
used to clear input denominators. No wide grid enters a suspended frame. -/
theorem V.widen {ι : Type} {b d q w W : ι → ℕ} {x : ι → Bits}
    {X : (i : ι) → Mat (ZMod (q i)) (d i)} [∀ i, NeZero (q i)]
    (v : V b x (fun i => zmcode (w i) (X i)))
    (width : V b x (fun i => un (W i)))
    (small : ∀ i, q i < 2^w i)
    (room : GridRoom b d W) :
    V b x (fun i => zmcode (W i) (X i)) := by
  unfold zmcode mcode at *
  apply V.gridBuild v.gridLength room
  intro κ j r s u env row col
  have raw := ((v.weaken j env).gridGet (p:=r) (q:=s) row col).zabs
  refine ((raw.toFixed (width.weaken j env)).natCode).congr fun i => ?_
  rw [Int.natAbs_natCast,fixed_exact ((ZMod.val_lt _).trans (small (j i)))]

namespace Case
theorem smallLeaf {ι : Type} {j : ι → Case} {q : ι → ℕ} [∀ i, NeZero (q i)]
    {X : (i : ι) → Mat (ZMod (q i)) (j i).d} {u : ι → Bits}
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (a : V (fun i => (j i).budget) u (fun i => zmcode (j i).thin (X i)))
    (cq : V (fun i => (j i).budget) u (fun i => fixed (j i).thin (q i)))
    (hq : ∀ i, 2 ≤ q i) (hi : ∀ i, q i ≤ Residue.limit (j i)) :
    V (fun i => (j i).budget) u (fun i => [Residue.reach (Residue.gen (j i) (q i)) 0 (X i)]) := by
  have cw := localRoom.weaken j input
  have small (i : ι) : q i < 2^(j i).thin := by
    have := (j i).thin_ok _ (hi i)
    exact Nat.size_le.mp (by omega)
  have wideQ := (cq.toFixed cw).congr (z:=fun i => fixed (j i).roomBits (q i))
    fun i => by rw [fixed_exact (small i)]
  exact localLeaf input (a.widen cw small (grid_big.sub j)) cw wideQ hq
    (fun i => (j i).width_ok _ (hi i)) (fun i => (j i).mag_ok) (grid_big.sub j)

#print axioms V.widen
#print axioms smallLeaf
end Case
end FastLaw.TM
