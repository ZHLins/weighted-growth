import SearchSound
import ModParam
import LawTape

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen Hom FastLaw.Residue

theorem packet_run : F Case.pay Case.bits (fun i => un (packet i)) :=
  (Case.payDim.mul Case.payDim).mul Case.payRoom

theorem count_run : F Case.pay Case.bits (fun i => un (count i)) :=
  Case.paySlots.add (packet_run.add packet_run)

theorem power_run : F Case.pay Case.bits (fun i => un (6*i.d^3)) := by
  refine ((F.const Case.payFits (un 6)).mul (m:=fun _ => 6)
    ((Case.payDim.mul Case.payDim).mul Case.payDim)).congr ?_
  intro i
  simp only [pow_succ,pow_zero,one_mul]

def body : Idx → Bits
  | .inl _ => []
  | .inr r => code r

theorem key_eq (a : Idx) : key a = duo (data a).bits (body a) := by cases a <;> rfl

theorem fits_code : Fits (fun r : Goal => r.data.pay) code := by
  have w := Case.payRoom.dst.number.sub Goal.data
  have d := Case.payDim.dst.number.sub Goal.data
  have t : Fits (fun r : Goal => r.data.pay) (fun r => fixed r.data.roomBits r.q) :=
    w.mono fun r => (fixed_length _ _).le
  have k := (power_run.dst.number.sub Goal.data).mono (s:=Goal.k) Goal.ok
  exact t.duo (k.unary.duo (Fits.zmcode w d Goal.X))

theorem fits_key : Fits game.cost key := by
  obtain ⟨k,t⟩ := fits_code
  have fit : Fits game.cost body := by
    refine ⟨k,?_⟩
    rintro (i|r)
    · exact Nat.zero_le _
    exact t r
  rw [funext key_eq]
  exact (Case.payFits.sub data).duo fit

theorem sized : F game.cost game.key (fun i => un (game.size i)) := by
  have raw : F game.cost key (fun i => duo (data i).bits (body i)) :=
    (F.refl fits_key).congr key_eq
  exact count_run.weaken data raw.fst

variable {J : Type} {j : J → Case} {u v : J → Bits} {q : J → ℕ}

theorem read_pair
    (input : F (fun i => (j i).pay) u (fun i => (j i).bits))
    (a : F (fun i => (j i).pay) u v)
    (len : ∀ i, (v i).length = count (j i))
    (cq : F (fun i => (j i).pay) u (fun i => fixed (j i).roomBits (q i)))
    (lo : ∀ i, 2 ≤ q i) (hi : ∀ i, q i ≤ limit (j i)) :
    F (fun i => (j i).pay) u (fun i =>
      zmcode (j i).roomBits (first (j i) (q i) (v i))) ∧
    F (fun i => (j i).pay) u (fun i =>
      zmcode (j i).roomBits (second (j i) (q i) (v i))) := by
  have mat := a.dropBits (Case.paySlots.weaken j input)
  have n := packet_run.weaken j input
  have cd := Case.payDim.weaken j input
  have cw := Case.payRoom.weaken j input
  have hw := fun i => (j i).width_ok _ (hi i)
  constructor
  · apply (mat.takeBits n).drawMatrix cd cw cq lo hw
    intro i
    simp only [List.length_take,List.length_drop,len,count,packet]
    omega
  apply (mat.dropBits n).drawMatrix cd cw cq lo hw
  intro i
  simp only [List.length_drop,len,count,packet]
  omega

theorem makeKey {d : J → ℕ} {X : (i : J) → Mat (ZMod (q i)) (j i).d}
    (input : F (fun i => (j i).pay) u (fun i => (j i).bits))
    (cq : F (fun i => (j i).pay) u (fun i => fixed (j i).roomBits (q i)))
    (cd : F (fun i => (j i).pay) u (fun i => un (d i)))
    (a : F (fun i => (j i).pay) u (fun i => zmcode (j i).roomBits (X i)))
    (lo : ∀ i, 2 ≤ q i) (hi : ∀ i, q i ≤ limit (j i)) (ok : ∀ i, d i ≤ 6*(j i).d^3) :
    F (fun i => (j i).pay) u (fun i => key
      (down (j i) (q i) (lo i) (hi i) (d i) (ok i) (X i))) :=
  input.pair (cq.pair (cd.pair a))

theorem makeJoin {b : J → ℕ} {flag : J → Bool} {l r : J → Idx}
    (cf : F b u (fun i => [flag i]))
    (left : F b u (fun i => key (l i))) (right : F b u (fun i => key (r i))) :
    F b u (fun i => join (flag i) (l i) (r i)) := by
  have empty := F.const cf.src []
  have use := (F.const cf.src [true]).append
    ((left.pair empty).wrap.append ((F.const cf.src [false]).append (right.pair empty)))
  exact cf.branch use (F.const cf.src (tip false))

#print axioms count_run
#print axioms power_run
#print axioms fits_key
#print axioms sized
#print axioms read_pair
#print axioms makeKey
#print axioms makeJoin
end FastLaw.TM.Search
