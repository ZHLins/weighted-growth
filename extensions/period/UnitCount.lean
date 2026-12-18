import UnitChain

namespace FastLaw

/-- Record a fiber label and one bit distinguishing its representative
from the unique possible translate of the representative. -/
theorem gap_card (k t : ℕ) (A B : Subgroup (ZMod (2^(k+1)))ˣ)
    (ab : Nat.card (A ⊓ B : Subgroup (ZMod (2^(k+1)))ˣ) ≤ t) (bt : t < Nat.card B)
    (bound : ∀ b ∈ B, (Set.range (fun a : A =>
      ((a.val : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1))).ncard ≤ t) :
    Nat.card A ≤ 2*t := by
  classical
  rcases unit_chain k t A B ab bt with small|⟨b,hb,gap⟩
  · exact small
  let f := fun a : A => ((a.val : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1)
  let label : A → Set.range f := fun a => ⟨f a,Set.mem_range_self a⟩
  choose r hr using (fun y : Set.range f => y.property)
  have rel (a : A) (h : a ≠ r (label a)) :
      (a.val : ZMod (2^(k+1))) = (r (label a)).val + 2^k := by
    rcases gap a.val (r (label a)).val (hr (label a)).symm with e|e
    · exact False.elim (h (Subtype.ext (Units.ext e)))
    · exact e
  let code : A → Bool × Set.range f := fun a => (decide (a = r (label a)),label a)
  have inj : Function.Injective code := by
    intro x y h
    have lab : label x = label y := congrArg Prod.snd h
    have eq : decide (x = r (label x)) = decide (y = r (label y)) := congrArg Prod.fst h
    by_cases hx : x = r (label x)
    · have hy : y = r (label y) := of_decide_eq_true (eq.symm.trans (decide_eq_true hx))
      exact hx.trans ((congrArg r lab).trans hy.symm)
    · have hy : y ≠ r (label y) := of_decide_eq_false (eq.symm.trans (decide_eq_false hx))
      apply Subtype.ext
      apply Units.ext
      rw [rel x hx,rel y hy,lab]
  have card := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,show Nat.card Bool=2 by simp] at card
  exact card.trans (Nat.mul_le_mul_left _ (bound b hb))

theorem abstract_card (k t X Y D : ℕ) (A B : Subgroup (ZMod (2^(k+1)))ˣ)
    (ab : Nat.card (A ⊓ B : Subgroup (ZMod (2^(k+1)))ˣ) ≤ t)
    (pt : 0<t) (a : X * Nat.card A = (2^(k+1)).totient * t)
    (b : Y * Nat.card B = (2^(k+1)).totient * t)
    (xd : X ≤ D) (yd : Y ≤ D) (union : A=B ∨ X+Y ≤ D)
    (left : ∀ b ∈ B, (Set.range (fun a : A =>
      ((a.val : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1))).ncard ≤ t)
    (right : ∀ a ∈ A, (Set.range (fun b : B =>
      ((b.val : ZMod (2^(k+1)))-1)*((a : ZMod (2^(k+1)))-1))).ncard ≤ t) :
    (2^(k+1)).totient ≤ D := by
  by_cases small : Nat.card A ≤ t
  · apply Nat.le_of_mul_le_mul_right _ pt
    rw [← a]
    exact Nat.mul_le_mul xd small
  by_cases small' : Nat.card B ≤ t
  · apply Nat.le_of_mul_le_mul_right _ pt
    rw [← b]
    exact Nat.mul_le_mul yd small'
  rcases union with eq|both
  · rw [eq,inf_idem] at ab
    exact False.elim (small' ab)
  have halfA := gap_card k t A B ab (lt_of_not_ge small') left
  have halfB := gap_card k t B A (by rwa [inf_comm]) (lt_of_not_ge small) right
  have c := Nat.add_le_add (Nat.mul_le_mul_left X halfA) (Nat.mul_le_mul_left Y halfB)
  rw [a,b,← add_mul X Y,← two_mul,← mul_assoc,mul_left_comm (X+Y) 2,← mul_assoc] at c
  exact (Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right c pt) (by decide)).trans both

#check abstract_card
#print axioms gap_card
#print axioms abstract_card
end FastLaw
