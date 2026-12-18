import TotalTape

namespace FastLaw.TM
open WG.Tape WG.Valid WG.EndToEnd WG.MachineC

/-- The language of valid encodings whose matrix semigroup has
subexponential growth in the journal formulation. -/
def Accepts (z : Bits) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (a : ℕ) (_ : 0 < a) (A : Fin a → Mat d),
    z = inputBits d (input A) ∧ WG.Journal.Subexp A

theorem Task.accept (t : TM.Task) : t.y = true ↔ Accepts t.z := by
  rw [t.meaning]
  constructor
  · rintro ⟨i,e,h⟩
    exact ⟨i.d,i.hd,i.a,i.ha,i.A,e,h⟩
  · rintro ⟨d,hd,a,ha,A,e,h⟩
    exact ⟨⟨d,a,hd,ha,A⟩,e,h⟩

/-- A single pair of devices. On a malformed input the running time is
polynomial in its actual length, with no decoded parameter in the bound.
The last estimate is a length-only bound on every input. -/
theorem all_inputs :
    ∃ (p : Op) (hw : 1 < WG.Multi.width p) (K : ℕ), 0 < K ∧ FiniteGuard p ∧
    (∀ z : Bits, ¬ Legal z → Guarded p hw z false ((z.length+2)^K)) ∧
    (∀ d a : ℕ, ∀ A : Fin a → Mat d, 0 < d → 0 < a →
      let u := inputBits d (input A)
      Guarded p hw u (Hom.answer A) (2^(K*d^3)*(u.length+1)^K) ∧
      (Hom.answer A = true ↔ WG.Journal.Subexp A) ∧
      (Hom.answer A = false ↔ WG.Public.Free A) ∧
      (Hom.answer A = true ↔ Holds A (pair d).1 (pair d).2)) ∧
    (∀ z : Bits, ∃ y : Bool,
      let m := z.length / 10
      Guarded p hw z y (2^(K*(m*Nat.sqrt m))*(z.length+2)^K) ∧
      (y = true ↔ Accepts z)) := by
  obtain ⟨p,hw,k,hk,finite,run⟩ := Task.clocks.2
  refine ⟨p,hw,2*k,by omega,finite,?_,?_,?_⟩
  · intro z h
    have r := run (Task.bad z h)
    rw [Task.bad_cost z h] at r
    exact r.mono (Task.padded _ _)
  · intro d a A hd ha u
    let i : Case := ⟨d,a,hd,ha,A⟩
    have r := run (Task.good i)
    rw [Task.cost_legal (i:=i) rfl] at r
    exact ⟨r.mono ((i.credit_power k).trans (budget_mono le_rfl (by omega : k+1 ≤ 2*k) _ _)),
      Task.journal i,(Hom.homogeneous A hd ha).2.1,Hom.answer_equiv A hd⟩
  · intro z
    obtain ⟨t,rfl⟩ := Task.exists_input z
    exact ⟨t.y,(run t).mono (t.uniform hk),t.accept⟩

#print Accepts
#print FiniteGuard
#check polynomial_validator
#check all_inputs
#print axioms Task.accept
#print axioms polynomial_validator
#print axioms all_inputs
end FastLaw.TM
