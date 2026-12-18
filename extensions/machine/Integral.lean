import Dimension
import MatrixCode
import WordCost
namespace FastLaw.TM
open WG.Height Hom
variable {d a s : ℕ}

def rational (Z : Mat ℤ d) : Mat ℚ d := (Int.castRingHom ℚ).mapMatrix Z

theorem numerator_q (Z : Mat ℤ d) : numerator (rational Z) = Z := by
  have e : ∀ i j, rational Z i j = (Z i j : ℚ) := fun _ _ => rfl
  ext i j
  simp [numerator,denominator,e]

theorem qmul (X Y : Mat ℤ d) : rational (X*Y) = rational X * rational Y :=
  map_mul ((Int.castRingHom ℚ).mapMatrix) _ _

theorem qbits (X : Mat ℚ d) (h : InputBits X s) :
    InputBits (rational (numerator X)) (s*(d*d+1)+1) := by
  apply reduced (q:=1) (Z:= numerator X)
  exact ⟨Nat.one_pos, Nat.one_le_pow _ _ (by decide), fun i j =>
    ⟨((clearInput X h).2.2 i j).1, by rw [Nat.cast_one,one_mul]; rfl⟩⟩

theorem inherits (A C : Fin a → Mat ℚ d) (hd : 0 < d)
    (scale : ∀ j, ∃ t : ℚ, t ≠ 0 ∧ C j = t • A j)
    (h : Holds A (pair d).1 (pair d).2) : Holds C (pair d).1 (pair d).2 := by
  have lift (x : Mat ℚ d) (hx : x ∈ Subsemigroup.closure (Set.range C)) :
      ∃ y ∈ Subsemigroup.closure (Set.range A), ∃ t : ℚ, t ≠ 0 ∧ x = t • y := by
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨_,Subsemigroup.subset_closure ⟨j,rfl⟩,scale j⟩
    | mul x y _ _ ih jh =>
      obtain ⟨u,hu,r,hr,rfl⟩ := ih
      obtain ⟨v,hv,t,ht,rfl⟩ := jh
      exact ⟨u*v,Subsemigroup.mul_mem _ hu hv,r*t,mul_ne_zero hr ht,
        by rw [smul_mul_assoc,mul_smul_comm,smul_smul]⟩
  intro p hp
  obtain ⟨x,hx,r,hr,ex⟩ := lift _ (hp false)
  obtain ⟨y,hy,t,ht,ey⟩ := lift _ (hp true)
  have e : p = fun b => if b then t • y else r • x := by
    funext b
    cases b
    · exact ex
    · exact ey
  rw [e]
  exact (pair_scale_iff hd x y r t hr ht).mpr
    (h (fun b => if b then y else x) (by intro b; cases b; exact hx; exact hy))

namespace Case
def J (i : Case) (j : Fin i.a) := rational (numerator (i.A j))

theorem Jbits (i : Case) (j : Fin i.a) : InputBits (i.J j) i.magnitude :=
  qbits _ ((canonical_bits i.A).2 j)

theorem Janswer (i : Case) : answer i.J = answer i.A := by
  have rel (j : Fin i.a) : ∃ t : ℚ, t ≠ 0 ∧ i.J j = t • i.A j := by
    have e := clearInput _ ((canonical_bits i.A).2 j)
    exact ⟨(denominator (i.A j) : ℚ),Nat.cast_ne_zero.mpr e.1.ne',
      Matrix.ext fun r c => ((e.2.2 r c).2).symm⟩
  apply Bool.eq_iff_iff.mpr
  rw [answer_equiv _ i.hd,answer_equiv _ i.hd]
  refine ⟨inherits i.J i.A i.hd ?_,inherits i.A i.J i.hd rel⟩
  intro j
  obtain ⟨t,ht,e⟩ := rel j
  exact ⟨_,inv_ne_zero ht,by rw [e,inv_smul_smul₀ ht]⟩

theorem Jword (i : Case) (u : List (Fin i.a)) :
    (u.map i.J).prod = rational (integerWord i.A u) := by
  unfold integerWord
  induction u with
  | nil => exact (map_one ((Int.castRingHom ℚ).mapMatrix)).symm
  | cons x u ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih,qmul]; rfl

theorem Jshort (i : Case) {X : Mat ℚ i.d} (h : X ∈ short i.J (N i.d+1)) :
    ∃ u : List (Fin i.a), u.length ≤ N i.d+1 ∧ X = rational (integerWord i.A u) := by
  obtain ⟨u,_,l,rfl⟩ := h
  exact ⟨u,l,i.Jword u⟩

theorem Jwide (i : Case) : 2^(24*i.d^3)*(i.bits.length+1) ≤ i.precision := by
  have h : i.bits.length ≤ i.magnitude :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (i.d*i.d))).trans (Nat.le_succ _)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by decide : 24 ≤ 40))) (Nat.succ_le_succ h)
#print axioms Jbits
#print axioms Janswer
#print axioms Jshort
#print axioms Jwide
end Case
end FastLaw.TM
