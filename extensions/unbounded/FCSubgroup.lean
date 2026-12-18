import Further

/- In a group with finite conjugacy classes each finitely generated
   subgroup has center of finite index. -/
namespace FCGrowth
open Subgroup

def FC (G : Type) [Group G] : Prop :=
  ∀ x : G, (Set.range (fun g : G => g * x * g⁻¹)).Finite

variable {G : Type} [Group G]

theorem one_centralizer (fc : FC G) (x : G) :
    (centralizer ({x} : Set G)).FiniteIndex := by
  have fin : (conjugatesOf x).Finite :=
    (fc x).subset (fun _ hx => isConj_iff.mp hx)
  constructor
  rw [index_centralizer_eq_ncard]
  exact ((Set.ncard_pos fin).mpr ⟨x,mem_conjugatesOf_self⟩).ne'

theorem finite_centralizer (fc : FC G) (S : Set G) (hs : S.Finite) :
    (centralizer S).FiniteIndex := by
  let := hs.to_subtype
  rw [centralizer_eq_iInf,← iInf_subtype'']
  exact finiteIndex_iInf (fun x => one_centralizer fc x.val)

theorem finite_center (fc : FC G) (S : Set G) (hs : S.Finite) :
    (center (closure S)).FiniteIndex := by
  let := finite_centralizer fc S hs
  apply finiteIndex_of_le (H := (centralizer S).subgroupOf (closure S))
  intro x hx
  have h : (x : G) ∈ centralizer (closure S) := by
    rw [centralizer_closure]
    exact hx
  exact mem_center_iff.mpr fun y => Subtype.ext (h y.val y.property)

theorem finite_part (fc : FC G) (S : Set G) (hs : S.Finite) :
    Group.IsVirtuallyNilpotent (Subgroup.closure S) :=
  ⟨center (closure S),inferInstance,finite_center fc S hs⟩

#check FC
#check finite_part
#print axioms one_centralizer
#print axioms finite_centralizer
#print axioms finite_center
#print axioms finite_part
end FCGrowth
