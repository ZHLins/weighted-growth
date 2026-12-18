import HomSelect
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
namespace FastLaw.Hom
open Module WG.Height
variable {d k m : ℕ}

def zlift (m : ℕ) (Z : Matrix (Fin d) (Fin d) ℤ) : Vec d m :=
  fun t => ((t : Multiset (Slot d)).map (fun p => (Z p.1 p.2 : ℚ))).prod

theorem lift_scaled (X : Mat ℚ d) (m : ℕ) :
    zlift m (numerator X) = ((denominator X : ℚ)^m) • lift m X := by
  have entry (p : Slot d) : (numerator X p.1 p.2 : ℚ) = (denominator X : ℚ) * coord X p := by
    exact (clearEntry (X p.1 p.2) (Finset.dvd_prod_of_mem
      (fun i : Slot d => (X i.1 i.2).den) (Finset.mem_univ p))).symm
  have all (w : Multiset (Slot d)) :
      (w.map (fun p => (numerator X p.1 p.2 : ℚ))).prod =
        (denominator X : ℚ)^w.card * (w.map (coord X)).prod := by
    induction w using Multiset.induction_on with
    | empty => simp
    | cons a w ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ]
      rw [entry]
      ring
  funext t
  have h := all (t : Multiset (Slot d))
  rw [Sym.card_coe] at h
  exact h

theorem clear_independent (m : ℕ) (v : Fin k → Mat ℚ d) :
    LinearIndependent ℚ (fun i => zlift m (numerator (v i))) ↔
      LinearIndependent ℚ (fun i => lift m (v i)) := by
  have pos (i : Fin k) : 0 < denominator (v i) :=
    Finset.prod_pos (fun a _ => Rat.den_pos _)
  let w : Fin k → ℚˣ := fun i =>
    Units.mk0 ((denominator (v i) : ℚ)^m) (pow_ne_zero _ (by exact_mod_cast (pos i).ne'))
  simp_rw [lift_scaled]
  exact LinearIndependent.units_smul_iff (R:=ℚ) (fun i => lift m (v i)) w

theorem as_range (B : List (Mat ℚ d)) (m : ℕ) :
    pool m B = Submodule.span ℚ (Set.range (fun i => lift m (B.get i))) := by
  unfold pool
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hX
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩

theorem pool_independent (B : List (Mat ℚ d)) (m : ℕ) :
    LinearIndependent ℚ (fun i => lift m (B.get i)) ↔ B.length ≤ finrank ℚ (pool m B) := by
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin,as_range]
  rfl

theorem pool_max (B : List (Mat ℚ d)) (m : ℕ) : finrank ℚ (pool m B) ≤ B.length := by
  rw [as_range]
  classical
  apply (finrank_span_le_card (R:=ℚ) _).trans
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin _)

theorem push_iff (B : List (Mat ℚ d)) (X : Mat ℚ d)
    (ind : B.length ≤ finrank ℚ (pool m B)) :
    LinearIndependent ℚ (fun i => lift m ((X::B).get i)) ↔ lift m X ∉ pool m B := by
  rw [pool_independent,List.length_cons]
  constructor
  · intro h hmem
    have eq : pool m (X::B) = pool m B := by
      apply le_antisymm _ (poolMono _ _ _)
      apply Submodule.span_le.mpr
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hmem
      · exact Submodule.subset_span hy
    rw [eq] at h
    exact Nat.not_succ_le_self _ (h.trans (pool_max B m))
  · exact fun n => Nat.succ_le_of_lt (ind.trans_lt (poolGrowth B X n))

theorem cons_num (X : Mat ℚ d) (B : List (Mat ℚ d)) :
    Fin.cons (numerator X) (fun i => numerator (B.get i)) =
      (fun i => numerator ((X::B).get i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp

#print axioms lift_scaled
#print axioms clear_independent
#print axioms pool_independent
#print axioms push_iff
#print axioms cons_num
end FastLaw.Hom
