import ShiftLaw

namespace LawBound
noncomputable section

/-- The shear and a homogeneous Jordan block with rational eigenvalue c. -/
def jordan (n : ℕ) (c : ℚ) : Bool → Shift.End n
  | false => Shift.letters n false
  | true => {
      toFun := fun z =>
        (fun j => c * z.1 j + (if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩),z.2)
      map_add' := by
        intro z t
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,mul_add,add_add_add_comm]
      map_smul' := by
        intro a z
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,mul_add,mul_left_comm] }

theorem jordan_false (n : ℕ) (c : ℚ) (z : Shift.Space n) :
    jordan n c false z = (fun j => (if j.val = 0 then z.2 else 0) + z.1 j,z.2) := rfl

theorem jordan_true (n : ℕ) (c : ℚ) (z : Shift.Space n) :
    jordan n c true z =
      (fun j => c * z.1 j + (if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩),z.2) := rfl

#check jordan_false
#check jordan_true
#print axioms jordan_true
end
end LawBound
