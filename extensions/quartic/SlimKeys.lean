import VDraw
import VLaw
import VWiden

namespace FastLaw.TM.Slim
open FastLaw.TM.Search (Game fork tip)
open WG.Tape WG.Input WG.Gen Hom FastLaw.Residue

theorem packet_run : V Case.budget Case.bits (fun i => un (packet i)) :=
  (Case.localDim.mul Case.localDim Case.grid_thin.sq).mul Case.localThin Case.grid_thin.packet

theorem count_run : V Case.budget Case.bits (fun i => un (count i)) :=
  Case.localSlots.add (packet_run.add packet_run)

theorem power_run : V Case.budget Case.bits (fun i => un (6*i.d^3)) := by
  refine ((V.const Case.rawFits (un 6)).mul (m:=fun _ => 6)
    ((Case.localDim.mul Case.localDim Case.grid_thin.sq).mul Case.localDim Case.cubeFits) (Case.cubeFits.scale 6)).congr ?_
  intro i
  simp only [pow_succ,pow_zero,one_mul]

def body : Idx → Bits
  | .inl _ => []
  | .inr r => code r

theorem key_eq (a : Idx) : key a = duo (data a).bits (body a) := by cases a <;> rfl

theorem fits_code : Sized (fun r : Goal => r.data.budget) code := by
  have w := Case.localThin.dst.number.sub Goal.data
  have t : Sized (fun r : Goal => r.data.budget) (fun r => fixed r.data.thin r.q) :=
    w.mono fun r => (fixed_length _ _).le
  have k := (power_run.dst.number.sub Goal.data).mono (s:=Goal.k) Goal.ok
  exact t.duo (k.unary.duo ((Case.grid_thin.sub Goal.data).mod Goal.X))

theorem fits_key : Sized game.cost key := by
  obtain ⟨k,t⟩ := fits_code
  have fit : Sized game.cost body := by
    refine ⟨k,?_⟩
    rintro (i|r)
    · exact Nat.zero_le _
    exact t r
  rw [funext key_eq]
  exact (Case.rawFits.sub data).duo fit

theorem sized : V game.cost game.key (fun i => un (game.size i)) := by
  have raw : V game.cost key (fun i => duo (data i).bits (body i)) :=
    (V.refl fits_key).congr key_eq
  exact count_run.weaken data raw.fst

variable {J : Type} {j : J → Case} {u v : J → Bits} {q : J → ℕ}

theorem read_pair
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (a : V (fun i => (j i).budget) u v)
    (len : ∀ i, (v i).length = count (j i))
    (cq : V (fun i => (j i).budget) u (fun i => fixed (j i).thin (q i)))
    (lo : ∀ i, 2 ≤ q i) (hi : ∀ i, q i ≤ limit (j i)) :
    V (fun i => (j i).budget) u (fun i =>
      zmcode (j i).thin (first (j i) (q i) (v i))) ∧
    V (fun i => (j i).budget) u (fun i =>
      zmcode (j i).thin (second (j i) (q i) (v i))) := by
  have mat := a.dropBits (Case.localSlots.weaken j input)
  have n := packet_run.weaken j input
  have cd := Case.localDim.weaken j input
  have cw := Case.localThin.weaken j input
  have hw := fun i => (j i).thin_ok _ (hi i)
  constructor
  · apply (mat.takeBits n).drawMatrix cd cw cq lo hw (Case.grid_thin.sub j)
    intro i
    simp only [List.length_take,List.length_drop,len,count,packet]
    omega
  apply (mat.dropBits n).drawMatrix cd cw cq lo hw (Case.grid_thin.sub j)
  intro i
  simp only [List.length_drop,len,count,packet]
  omega

theorem makeKey {d : J → ℕ} {X : (i : J) → Mat (ZMod (q i)) (j i).d}
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (cq : V (fun i => (j i).budget) u (fun i => fixed (j i).thin (q i)))
    (cd : V (fun i => (j i).budget) u (fun i => un (d i)))
    (a : V (fun i => (j i).budget) u (fun i => zmcode (j i).thin (X i)))
    (lo : ∀ i, 2 ≤ q i) (hi : ∀ i, q i ≤ limit (j i)) (ok : ∀ i, d i ≤ 6*(j i).d^3) :
    V (fun i => (j i).budget) u (fun i => key
      (down (j i) (q i) (lo i) (hi i) (d i) (ok i) (X i))) :=
  input.pair (cq.pair (cd.pair a))

theorem makeJoin {b : J → ℕ} {flag : J → Bool} {l r : J → Idx}
    (cf : V b u (fun i => [flag i]))
    (left : V b u (fun i => key (l i))) (right : V b u (fun i => key (r i))) :
    V b u (fun i => join (flag i) (l i) (r i)) := by
  have empty := V.const cf.src []
  have use := (V.const cf.src [true]).append
    ((left.pair empty).wrap.append ((V.const cf.src [false]).append (right.pair empty)))
  exact cf.branch use (V.const cf.src (tip false))

#print axioms count_run
#print axioms power_run
#print axioms fits_key
#print axioms sized
#print axioms read_pair
#print axioms makeKey
#print axioms makeJoin
end FastLaw.TM.Slim
