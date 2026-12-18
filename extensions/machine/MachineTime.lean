import Selection
import InputMatrices
import Finish

/-! One fixed program for the homogeneous-basis test on the original
dimension-prefixed rational encoding. Neither the bit length nor a
running-time bound is part of the input. -/
namespace FastLaw.TM
open WG.Tape WG.Gen WG.Height WG.EndToEnd WG.MachineC

theorem budget_mono {c c' k k' : ℕ} (hc : c ≤ c') (hk : k ≤ k') (d s : ℕ) :
    budget c k d s ≤ budget c' k' d s :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc))
    (Nat.pow_le_pow_right (Nat.succ_pos s) hk)

theorem Observed.le {p : Op} {u : Bits} {y : Bool} {m s m' s' : ℕ}
    (h : Observed p u y m s) (hm : m ≤ m') (hs : s ≤ s') : Observed p u y m' s' := by
  obtain ⟨⟨i,hi,e⟩,⟨j,hj,r⟩⟩ := h
  exact ⟨⟨i,hi.trans hm,e⟩,⟨j,hj.trans hs,r⟩⟩

namespace Case
theorem read_seeds : F credit bits seeds := by
  apply input_matrices.congr
  intro i
  have aux : (fun j => numerator (i.A j)) = (fun j => numerator (i.J j)) :=
    funext fun j => (numerator_q _).symm
  rw [aux]
  simp only [seeds,rcode,vec,List.ofFn_eq_map,List.flatMap_map]

theorem construct_basis :
    F credit bits (fun i => vec (rcode i.precision) (Hom.basis i.J)) :=
  selection read_seeds

theorem decide_bits : F credit bits out := finish construct_basis

/-- Stack steps and both tape simulations with their separate exponents. -/
theorem fast_machine :
    ∃ p c k, 1 ≤ k ∧ MatrixRuns p c k ∧ MatrixDevices p c k :=
  compile_bits decide_bits

/-- Same exponents for both tape models. The finite program is chosen
before the input dimension, number of generators or matrix entries. -/
theorem full_time :
    ∃ (p : Op) (C K : ℕ), 0 < C ∧ 0 < K ∧ Hardware p ∧
    ∀ d a : ℕ, ∀ A : Fin a → Matrix (Fin d) (Fin d) ℚ, 0 < d → 0 < a →
      let u := inputBits d (input A)
      let T := 2^(C*d^3)*(u.length+1)^K
      Observed p u (Hom.answer A) T T ∧
      (Hom.answer A = true ↔ Slow A) ∧
      (Hom.answer A = false ↔ WG.Public.Free A) ∧
      (Hom.answer A = true ↔ Holds A (pair d).1 (pair d).2) := by
  obtain ⟨p,c,k,hk,_,hw,h⟩ := fast_machine
  refine ⟨p,2*c+6,2*k,by omega,by omega,hw,?_⟩
  intro d a A hd ha u T
  obtain ⟨r,ans⟩ := h d a A hd ha
  have le : budget (c+1) k d u.length ≤ budget (2*c+6) (2*k) d u.length :=
    budget_mono (by omega) (by omega) _ _
  exact ⟨r.le le le_rfl,ans⟩

#check full_time
#print axioms read_seeds
#print axioms construct_basis
#print axioms decide_bits
#print axioms fast_machine
#print axioms full_time
end Case
end FastLaw.TM
