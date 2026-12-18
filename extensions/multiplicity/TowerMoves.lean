import FieldBlock

namespace LawBound
noncomputable section
variable {U V : IntermediateField ℚ ℂ}

/-- A rational shear and a Jordan block with a second diagonal multiplier. -/
def tower (n : ℕ) (a : U) (b : V) (W : V →ₗ[ℚ] U) :
    Bool → Module.End ℚ ((Fin n → U) × V)
  | false => {
      toFun := fun z => (fun j => (if j.val = 0 then W z.2 else 0) + z.1 j,z.2)
      map_add' := by
        intro z t
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,add_add_add_comm]
      map_smul' := by
        intro s z
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,smul_add] }
  | true => {
      toFun := fun z =>
        (fun j => a * z.1 j + (if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩),b⁻¹ * z.2)
      map_add' := by
        intro z t
        refine Prod.ext ?_ (by simp [mul_add])
        funext j
        by_cases h : j.val = 0 <;> simp [h,mul_add,add_add_add_comm]
      map_smul' := by
        intro s z
        refine Prod.ext ?_ (by simp [Algebra.smul_def,mul_left_comm])
        funext j
        by_cases h : j.val = 0 <;> simp [h,Algebra.smul_def,mul_add,mul_left_comm] }

theorem tower_false (n : ℕ) (a : U) (b : V) (W : V →ₗ[ℚ] U) (z : (Fin n → U) × V) :
    tower n a b W false z = (fun j => (if j.val = 0 then W z.2 else 0) + z.1 j,z.2) := rfl

theorem tower_true (n : ℕ) (a : U) (b : V) (W : V →ₗ[ℚ] U) (z : (Fin n → U) × V) :
    tower n a b W true z =
      (fun j => a * z.1 j + (if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩),b⁻¹ * z.2) := rfl

#check tower_false
#check tower_true
#print axioms tower_false
#print axioms tower_true
end
end LawBound
