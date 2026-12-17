import WeightedGrowth
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/- A boundary test for Lemma 4.12, independent of the proof of that lemma.
   The underlying field of the counterexample is the algebraic closure of F₂.
   No finitely generated semigroup counterexample is claimed. -/
namespace FieldBoundary
open Matrix
open scoped commutatorElement
noncomputable section
variable {K : Type} [Field K]
abbrev G (K : Type) [Field K] := GL (Fin 2) K

def shift (b : K) : G K :=
  GeneralLinearGroup.mkOfDetNeZero !![1,b;0,1] (by simp [Matrix.det_fin_two])

def dil (a : Kˣ) : G K :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : K),0;0,1] (by simp [Matrix.det_fin_two])

theorem shift_add (a b : K) : shift (a+b) = shift a * shift b := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem dil_mul (a b : Kˣ) : dil (a*b) = dil a * dil b := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil, Matrix.mul_apply, Fin.sum_univ_two]

theorem shift_zero : shift (0 : K) = 1 := by
  have h := shift_add (0 : K) 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem dil_one : dil (1 : Kˣ) = 1 := by
  have h := dil_mul (1 : Kˣ) 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem shift_ne (b : K) (hb : b ≠ 0) : shift b ≠ 1 := by
  intro h
  apply hb
  simpa [shift,Matrix.one_apply] using congrArg (fun z : G K => z.val 0 1) h

theorem comm (b : K) (a : Kˣ) :
    ⁅shift b, dil a⁆ = shift ((1 - (a:K))*b) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, dil, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem meet {I : Type} [Infinite I] (H : Subgroup (G K)) [H.FiniteIndex]
    (f : I → G K) : ∃ i j, i ≠ j ∧ (f i)⁻¹ * f j ∈ H := by
  by_contra! hn
  refine not_injective_infinite_finite (fun i => (f i : G K ⧸ H)) ?_
  intro i j h
  by_contra hne
  exact hn i j hne (QuotientGroup.eq.mp h)

theorem nonvirtual (K : Type) [Field K] [Infinite K] : ¬ Group.IsVirtuallyNilpotent (G K) := by
  classical
  have : Infinite Kˣ := by
    let S : Set K := Set.univ \ {0}
    have hs : S.Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
    let : Infinite S := hs.to_subtype
    exact Infinite.of_injective (fun a : S => Units.mk0 a.val a.property.2)
      (fun _ _ h => Subtype.ext (congrArg Units.val h))
  rintro ⟨H,hn,hf⟩
  obtain ⟨u,v,huv,ht⟩ := meet H (@shift K _)
  obtain ⟨a,b,hab,hd⟩ := meet H (@dil K _)
  have it : (shift u)⁻¹ = shift (-u) := by
    rw [inv_eq_iff_mul_eq_one, ← shift_add, add_neg_cancel, shift_zero]
  have idil : (dil a)⁻¹ = dil (a⁻¹) := by
    rw [inv_eq_iff_mul_eq_one, ← dil_mul, mul_inv_cancel, dil_one]
  rw [it, ← shift_add] at ht
  rw [idil, ← dil_mul] at hd
  have nz : (1:K) - ((a⁻¹ * b : Kˣ) : K) ≠ 0 := by
    intro he
    have he' : a⁻¹ * b = 1 := Units.ext (sub_eq_zero.mp he).symm
    exact hab (inv_mul_eq_one.mp he')
  have lower (n : ℕ) : ∃ z : K, z ≠ 0 ∧ shift z ∈ H.lowerCentralSeries n := by
    induction n with
    | zero =>
      refine ⟨-u+v, ?_, ht⟩
      intro eq
      exact huv (neg_add_eq_zero.mp eq)
    | succ n ih =>
      obtain ⟨z,hz,hm⟩ := ih
      refine ⟨_,mul_ne_zero nz hz,?_⟩
      rw [← comm, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hm hd
  obtain ⟨n,h⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hn
  obtain ⟨z,hz,hm⟩ := lower n
  rw [h, Subgroup.mem_bot] at hm
  exact shift_ne z hz hm

abbrev F := ZMod 2
abbrev L := AlgebraicClosure F

theorem finiteWords (l : List (G L)) : Finite (WG.Hull.words l) := by
  classical
  let e (g : G L) (p : Fin 2 × Fin 2) := g.val p.1 p.2
  let S : Set L := ⋃ g ∈ {g | g ∈ l}, Set.range (e g) ∪ Set.range (e g⁻¹)
  have hs : S.Finite := l.finite_toSet.biUnion (fun g _ =>
    (Set.finite_range (e g)).union (Set.finite_range (e g⁻¹)))
  let : Finite S := hs
  let T := IntermediateField.adjoin F S
  have : FiniteDimensional F T := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  have : Finite T := Module.finite_of_finite F
  let P (x : G L) := ∀ i j, x.val i j ∈ T
  have one : P 1 := by
    intro i j
    change (1 : Matrix (Fin 2) (Fin 2) L) i j ∈ T
    rw [Matrix.one_apply]
    split <;> simp
  have mult (x y : G L) (hx : P x) (hy : P y) : P (x*y) := by
    intro i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact T.add_mem (T.mul_mem (hx _ _) (hy _ _)) (T.mul_mem (hx _ _) (hy _ _))
  have inside (x : G L) (hx : x ∈ WG.Hull.words l) : P x ∧ P x⁻¹ := by
    refine Subgroup.closure_induction (p := fun y _ => P y ∧ P y⁻¹) ?_ ?_ ?_ ?_ hx
    · intro g hg
      constructor
      · intro i j
        exact IntermediateField.subset_adjoin F S (Set.mem_iUnion₂.mpr
          ⟨g,hg,Or.inl ⟨(i,j),rfl⟩⟩)
      · intro i j
        exact IntermediateField.subset_adjoin F S (Set.mem_iUnion₂.mpr
          ⟨g,hg,Or.inr ⟨(i,j),rfl⟩⟩)
    · exact ⟨one,by simpa⟩
    · intro a b _ _ ha hb
      exact ⟨mult a b ha.1 hb.1,by rw [_root_.mul_inv_rev]; exact mult _ _ hb.2 ha.2⟩
    · intro a _ ha
      exact ⟨ha.2,by rw [inv_inv]; exact ha.1⟩
  let fn (x : WG.Hull.words l) (i j : Fin 2) : T :=
    ⟨x.val.val i j,(inside x.val x.property).1 i j⟩
  refine Finite.of_injective fn ?_
  intro x y h
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg (fun v : T => v.val) (congrFun (congrFun h i) j)

theorem test :
    (∀ l : List (G L), Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
     ¬ Group.IsVirtuallyNilpotent (G L) := by
  refine ⟨fun l => ?_, nonvirtual L⟩
  have := finiteWords l
  exact ⟨⊥,(Subgroup.isNilpotent_iff_lowerCentralSeries _).mpr ⟨0,rfl⟩,
    Subgroup.finiteIndex_of_finite⟩

/-- No pair can generate a free positive semigroup: even one generator
    already has a repetition among its positive powers. -/
theorem noPair : ¬ WG.Journal.FreeInside (⊤ : Subsemigroup (G L)) := by
  rintro ⟨p,_,free⟩
  let H := WG.Hull.words [p false]
  have : Finite H := finiteWords _
  let x : H := ⟨p false, Subgroup.subset_closure (show p false ∈ [p false] by simp)⟩
  apply not_injective_infinite_finite (fun n : ℕ => x ^ (n + 1))
  intro i j e
  have eq := congrArg H.subtype e
  rw [map_pow, map_pow] at eq
  have h := free (List.replicate (i+1) false) (List.replicate (j+1) false)
    (by simp) (by simp) (by simpa using eq)
  simpa using congrArg List.length h

theorem outside : ¬ WG.Spectrum.Bounds L := by
  intro bound
  exact test.2 (WG.Passage.locallyVirtual bound (d := 2)
    (Units.coeHom _) Units.val_injective test.1)

theorem field_not_fg : ¬ WG.Passage.GeneratedField L :=
  fun fg => outside (WG.Spectrum.generatedField fg)

#check test
#check finiteWords
#check noPair
#print axioms finiteWords
#print axioms nonvirtual
#print axioms test
#print axioms noPair
#print axioms outside
#print axioms field_not_fg
end
end FieldBoundary
