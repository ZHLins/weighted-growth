import FieldBlock
import BlockLaw

/- A sum of observations of rational test matrices recovers the value
   of the run polynomial at a product of roots of unity. -/
namespace LawBound
open IntermediateField
noncomputable section
variable {U V : IntermediateField ℚ ℂ} {ι : Type}
variable (a : U) (b : V) (ha : a ≠ 0) (hb : b ≠ 0) (e : Module.Basis ι ℚ V)

def state (w : List Bool) (i : ι) : U × V :=
  (w.map (moves (multBy a ha) (multBy b⁻¹ (inv_ne_zero hb)) (bridge U e i))).prod (0,1)

theorem state_false (w : List Bool) (i : ι) :
    state a b ha hb e (false :: w) i =
      ((state a b ha hb e w i).1 + bridge U e i (state a b ha hb e w i).2,
        (state a b ha hb e w i).2) := by
  unfold state
  rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,moves_false]

theorem state_true (w : List Bool) (i : ι) :
    state a b ha hb e (true :: w) i =
      (a * (state a b ha hb e w i).1, b⁻¹ * (state a b ha hb e w i).2) := by
  unfold state
  rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,moves_true]
  rfl

theorem lower_state (w : List Bool) (i : ι) :
    (state a b ha hb e w i).2 = (b⁻¹) ^ w.count true := by
  induction w with
  | nil => simp [state]
  | cons c w ih =>
    cases c
    · simp only [state_false,ih,List.count_cons_of_ne (by decide : false ≠ true)]
    · simp only [state_true,ih,List.count_cons_self,pow_succ']

variable [Fintype ι]

def weighted (w : List Bool) : ℂ :=
  ∑ i, ((state a b ha hb e w i).1 : ℂ) * (e i : ℂ)

theorem weighted_false (w : List Bool) :
    weighted a b ha hb e (false :: w) =
      weighted a b ha hb e w + (b : ℂ)⁻¹ ^ w.count true := by
  simp only [weighted,state_false,IntermediateField.coe_add,add_mul,Finset.sum_add_distrib,
    lower_state,reconstruct,IntermediateField.coe_pow,IntermediateField.coe_inv]

theorem weighted_true (w : List Bool) :
    weighted a b ha hb e (true :: w) = (a : ℂ) * weighted a b ha hb e w := by
  simp only [weighted,state_true,IntermediateField.coe_mul,mul_assoc,Finset.mul_sum]

theorem eval_formula (w : List Bool) :
    (runs w).eval ((a:ℂ) * (b:ℂ)) = (b:ℂ) ^ w.count true * weighted a b ha hb e w := by
  induction w with
  | nil => simp [runs_nil,weighted,state]
  | cons c w ih =>
    cases c
    · have hn : (b:ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
      rw [runs_false,Polynomial.eval_add,Polynomial.eval_one,ih,weighted_false,
        List.count_cons_of_ne (by decide : false ≠ true), mul_add, ← mul_pow,
        mul_inv_cancel₀ hn,one_pow,add_comm]
    · rw [runs_true,Polynomial.eval_mul,Polynomial.eval_X,ih,weighted_true,
        List.count_cons_self,pow_succ]
      ring

theorem value_product {d : ℕ} {u v : List Bool} (hd : 0 < d)
    (law : Constants.Common ℚ d u v) (x y : ℂ) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (dim : (minpoly ℚ x).natDegree + (minpoly ℚ y).natDegree ≤ d) :
    (runs u).eval (x*y) = (runs v).eval (x*y) := by
  let U := ℚ⟮x⟯
  let V := ℚ⟮y⟯
  let a : U := ⟨x,mem_adjoin_simple_self ℚ x⟩
  let b : V := ⟨y,mem_adjoin_simple_self ℚ y⟩
  let : FiniteDimensional ℚ U := IntermediateField.adjoin.finiteDimensional
    (WG.Spectrum.integralRoot x hx)
  let : FiniteDimensional ℚ V := IntermediateField.adjoin.finiteDimensional
    (WG.Spectrum.integralRoot y hy)
  have ta := lift_torsion a hx
  have tb := lift_torsion b hy
  have ha := ta.isUnit.ne_zero
  have hb := tb.isUnit.ne_zero
  have ib : IsOfFinOrder b⁻¹ := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨orderOf b,tb.orderOf_pos,by rw [inv_pow,pow_orderOf_eq_one,inv_one]⟩
  let e := Module.finBasis ℚ V
  have hdim : Module.finrank ℚ U + Module.finrank ℚ V ≤ d := by
    rw [← rational_degree hx,← rational_degree hy] at dim
    exact dim
  have eq (i : Fin (Module.finrank ℚ V)) :
      state a b ha hb e u i = state a b ha hb e v i := by
    unfold state
    rw [block_law hd law _ _ _ (multBy_finite a ha ta)
      (multBy_finite b⁻¹ (inv_ne_zero hb) ib) hdim]
  change (runs u).eval ((a:ℂ)*(b:ℂ)) = (runs v).eval ((a:ℂ)*(b:ℂ))
  rw [eval_formula a b ha hb e u,eval_formula a b ha hb e v,counts_equal hd law]
  simp only [weighted,eq]

#check value_product
#print axioms lower_state
#print axioms eval_formula
#print axioms value_product
end
end LawBound
