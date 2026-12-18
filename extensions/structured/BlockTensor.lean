import GenericRows
import ProjectiveCut
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace FastLaw.TM.BlockTensor
open FastLaw.Hom LocalCut
open scoped Kronecker
variable {M N : Type} [Monoid M] [Monoid N]

/-- A relation in a two-letter alphabet gives a relation of equal length.
The separator is chosen so that the new words are still distinct. -/
theorem collision (p : Bool → M) (h : ¬ FreePair p) :
    ∃ x z : List Bool, x ≠ [] ∧ z ≠ [] ∧ x ≠ z ∧ x.length = z.length ∧
      (x.map p).prod = (z.map p).prod := by
  unfold FreePair at h
  push Not at h
  obtain ⟨u,v,_,_,eq,ne⟩ := h
  have bad : ¬ ∀ t, u ++ t::v = v ++ t::u :=
    fun e => ne (Detect.delimiter u v v u e)
  obtain ⟨t,ht⟩ := not_forall.mp bad
  refine ⟨u ++ t::v,v ++ t::u,by simp,by simp,ht,?_,?_⟩
  · simp only [List.length_append,List.length_cons]
    omega
  · simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,eq]

theorem code_injective (w : Bool → List Bool) (nw : ∀ b, w b ≠ [])
    (inj : Function.Injective w) (len : ∀ i j, (w i).length = (w j).length) :
    Function.Injective (fun u : List Bool => u.flatMap w) := by
  intro u
  induction u with
  | nil =>
    intro v e
    cases v with
    | nil => rfl
    | cons b v => simp [nw] at e
  | cons a u ih =>
    intro v e
    cases v with
    | nil => simp [nw] at e
    | cons b v =>
      simp only [List.flatMap_cons] at e
      obtain ⟨head,tail⟩ := List.append_inj e (len a b)
      rw [inj head,ih tail]

private theorem replace_eval (p : Bool → M) (w : Bool → List Bool) (u : List Bool) :
    ((u.flatMap w).map p).prod = (u.map (fun b => ((w b).map p).prod)).prod := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]

private theorem member (q : Bool → N) (S : Subsemigroup N) (hq : ∀ b, q b ∈ S)
    (u : List Bool) (hu : u ≠ []) : (u.map q).prod ∈ S := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    by_cases h : u = []
    · simpa [h] using hq b
    rw [List.map_cons,List.prod_cons]
    exact S.mul_mem (hq b) (ih h)

/-- The two coordinates acquire a common collision even when their
original relations have different lengths and unrelated words. -/
theorem common (p : Bool → M) (q : Bool → N) (hp : ¬ FreePair p)
    (S : Subsemigroup N) (hq : ∀ b, q b ∈ S)
    (nf : ∀ y, (∀ b : Bool, y b ∈ S) → ¬ FreePair y) :
    ∃ u v : List Bool, u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧
      (u.map p).prod = (v.map p).prod ∧ (u.map q).prod = (v.map q).prod := by
  obtain ⟨x,z,nx,nz,ne,len,eq⟩ := collision p hp
  let w := fun b : Bool => if b then z else x
  have nw (b : Bool) : w b ≠ [] := by cases b <;> simp [w,nx,nz]
  have inj : Function.Injective w := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  have lengths (i j : Bool) : (w i).length = (w j).length := by
    cases i <;> cases j <;> simp [w,len]
  have nonempty (u : List Bool) (h : u ≠ []) : u.flatMap w ≠ [] := by
    cases u with
    | nil => contradiction
    | cons b u => simp [nw]
  let y := fun b => ((w b).map q).prod
  obtain ⟨u,v,nu,nv,uv,l,e⟩ :=
    collision y (nf y (fun b => member q S hq _ (nw b)))
  refine ⟨u.flatMap w,v.flatMap w,nonempty _ nu,nonempty _ nv,
    fun h => uv (code_injective w nw inj lengths h),?_,?_⟩
  · have const : (fun b => ((w b).map p).prod) = fun _ => (x.map p).prod := by
      funext b
      cases b <;> simp [w,eq]
    rw [replace_eval,replace_eval,const,List.map_const',List.map_const',l]
  · rw [replace_eval,replace_eval]
    exact e

/-- The conclusion persists under any monoid map out of the product. -/
theorem combine {L : Type} [Monoid L] (op : M → N → L) (unit : op 1 1 = 1)
    (mul : ∀ x y u v, op (x*y) (u*v) = op x u * op y v)
    (p : Bool → M) (q : Bool → N) (hp : ¬ FreePair p)
    (S : Subsemigroup N) (hq : ∀ b, q b ∈ S)
    (nf : ∀ y, (∀ b : Bool, y b ∈ S) → ¬ FreePair y) :
    ¬ FreePair (fun b => op (p b) (q b)) := by
  have eval (u : List Bool) : (u.map (fun b => op (p b) (q b))).prod =
      op (u.map p).prod (u.map q).prod := by
    induction u with
    | nil => exact unit.symm
    | cons b u ih => simp only [List.map_cons,List.prod_cons,ih,mul]
  obtain ⟨u,v,hu,hv,ne,a,b⟩ := common p q hp S hq nf
  intro free
  apply ne (free u v hu hv ?_)
  rw [eval,eval,a,b]

theorem direct (p : Bool → M) (q : Bool → N) (hp : ¬ FreePair p)
    (S : Subsemigroup N) (hq : ∀ b, q b ∈ S)
    (nf : ∀ y, (∀ b : Bool, y b ∈ S) → ¬ FreePair y) :
    ¬ FreePair (fun b => (p b,q b)) :=
  combine Prod.mk rfl (fun _ _ _ _ => rfl) p q hp S hq nf

variable {K : Type} [Field K] {r t : ℕ}

theorem kronecker (p : Bool → Mat K r) (q : Bool → Mat K t)
    (hp : ¬ FreePair p) (S : Subsemigroup (Mat K t)) (hq : ∀ b, q b ∈ S)
    (nf : ∀ y, (∀ b : Bool, y b ∈ S) → ¬ FreePair y) :
    ¬ FreePair (fun b => (p b) ⊗ₖ (q b)) :=
  combine (fun x y => x ⊗ₖ y) Matrix.one_kronecker_one Matrix.mul_kronecker_mul p q hp S hq nf

/-- Neither factor must be invertible. The row supports are allowed to
depend on the generator, and the second factors need not commute. -/
theorem no_free (p : Bool → Mat K r) (q : Bool → Mat K t)
    (hp : ∀ b, GenericRows.Sparse (p b)) (S : Subsemigroup (Mat K t)) (hq : ∀ b, q b ∈ S)
    (nf : ∀ y, (∀ b : Bool, y b ∈ S) → ¬ FreePair y) :
    ¬ FreePair (fun b => (p b) ⊗ₖ (q b)) :=
  kronecker p q (GenericRows.no_free p hp) S hq nf

#print axioms collision
#print axioms code_injective
#print axioms common
#print axioms combine
#print axioms direct
#print axioms kronecker
#print axioms no_free
end FastLaw.TM.BlockTensor
