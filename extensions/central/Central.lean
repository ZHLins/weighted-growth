import Prune
import Mathlib.RingTheory.TwoSidedIdeal.Basic

namespace FastLaw.TM.Central
variable {A : Type*} [Ring A] [Algebra ℚ A] {x y : A}

/-- Right multiplication followed by a commutator. -/
def detect (A : Type*) [Ring A] [Algebra ℚ A] : A →ₗ[ℚ] (A → A → A) where
  toFun x a b := x * a * b - b * (x * a)
  map_add' x y := by
    funext a b
    simp only [Pi.add_apply, add_mul, mul_add]
    abel
  map_smul' c x := by
    funext a b
    simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

def core (A : Type*) [Ring A] [Algebra ℚ A] : Submodule ℚ A :=
  LinearMap.ker (detect A)

theorem mem_core : x ∈ core A ↔ ∀ a b : A, x * a * b = b * (x * a) := by
  rw [core, LinearMap.mem_ker]
  simp only [funext_iff, detect, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.zero_apply, sub_eq_zero]

theorem central (hx : x ∈ core A) (a : A) : x * a = a * x := by
  simpa using mem_core.mp hx 1 a

theorem right_mem (hx : x ∈ core A) (a : A) : x * a ∈ core A := by
  apply mem_core.mpr
  intro b c
  rw [mul_assoc x a b]
  exact mem_core.mp hx (a * b) c

theorem left_mem (hx : x ∈ core A) (a : A) : a * x ∈ core A := by
  rw [← central hx a]
  exact right_mem hx a

def ideal (A : Type*) [Ring A] [Algebra ℚ A] : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (core A : Set A) (core A).zero_mem
    (fun h k => (core A).add_mem h k) (fun h => (core A).neg_mem h)
    (fun h => left_mem h _) (fun h => right_mem h _)

theorem mem_ideal : x ∈ ideal A ↔ x ∈ core A := by
  simp only [ideal, TwoSidedIdeal.mem_mk', SetLike.mem_coe]

/-- This is the largest two-sided ideal inside the center. -/
theorem largest (I : TwoSidedIdeal A) :
    I ≤ ideal A ↔ ∀ z ∈ I, ∀ a : A, z * a = a * z := by
  constructor
  · intro h z hz
    exact central (mem_ideal.mp (h hz))
  · intro h z hz
    apply mem_ideal.mpr
    exact mem_core.mpr (fun a => h _ (I.mul_mem_right z a hz))

theorem eq_iff : detect A x = detect A y ↔ x - y ∈ core A := by
  rw [core, LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem congruence : (ideal A).ringCon x y ↔ detect A x = detect A y := by
  rw [TwoSidedIdeal.rel_iff, mem_ideal, eq_iff]

theorem mul_left (a : A) (h : detect A x = detect A y) :
    detect A (a * x) = detect A (a * y) := by
  rw [eq_iff, ← mul_sub]
  exact left_mem (eq_iff.mp h) a

theorem mul_right (a : A) (h : detect A x = detect A y) :
    detect A (x * a) = detect A (y * a) := by
  rw [eq_iff, ← sub_mul]
  exact right_mem (eq_iff.mp h) a

theorem mul {x' y' : A} (h : detect A x = detect A y)
    (h' : detect A x' = detect A y') :
    detect A (x * x') = detect A (y * y') :=
  (mul_right _ h).trans (mul_left _ h')

theorem commute (h : detect A x = detect A y) : x * y = y * x := by
  have c := central (eq_iff.mp h) y
  rw [sub_mul,mul_sub] at c
  exact sub_left_inj.mp c

/-- Commuting with the algebra and annihilating its commutators suffice. -/
theorem annihilator :
    x ∈ core A ↔ (∀ a : A, x * a = a * x) ∧ (∀ a b : A, x * (a*b - b*a) = 0) := by
  constructor
  · intro hx
    refine ⟨central hx, fun a b => ?_⟩
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mem_core.mp hx a b,
      central hx b, mul_assoc, sub_self]
  · rintro ⟨h,h'⟩
    apply mem_core.mpr
    intro a b
    have e := (mul_sub _ _ _).symm.trans (h' a b)
    rw [sub_eq_zero, ← mul_assoc, ← mul_assoc, h b, mul_assoc b] at e
    exact e

/-- Tests on any spanning family are sufficient. In finite dimension one
may use only the pairs of basis elements. -/
theorem spanning {S : Set A} (sp : Submodule.span ℚ S = ⊤) :
    x ∈ core A ↔ ∀ a ∈ S, ∀ b ∈ S, x * a * b = b * (x * a) := by
  refine ⟨fun hx a _ b _ => mem_core.mp hx a b, fun h => mem_core.mpr ?_⟩
  have all (z : A) : z ∈ Submodule.span ℚ S := by simp [sp]
  intro a b
  induction all a using Submodule.span_induction with
  | mem u hu =>
    induction all b using Submodule.span_induction with
    | mem v hv => exact h _ hu _ hv
    | zero => simp
    | add u v _ _ e f => rw [mul_add, add_mul, e, f]
    | smul r v _ e => rw [mul_smul_comm, smul_mul_assoc, e]
  | zero => simp
  | add u v _ _ e f => rw [mul_add, add_mul, mul_add, e, f]
  | smul r u _ e => rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, e]

#print axioms annihilator
#print axioms spanning

#print axioms mem_core
#print axioms largest
#print axioms congruence
#print axioms mul_left
#print axioms mul_right
#print axioms mul
#print axioms commute
end FastLaw.TM.Central
