import FastC
import Prices
namespace FastLaw
open WG.Fixed WG.Power WG.Greedy WG.Height
variable {s d b : ℕ}

def trials (A : Fin s → Mat ℚ d) : ℕ :=
  pairCalls (fun x y =>
    let z := FastLaw.pairLaw (· * ·) d (B d - 1) x y
    entriesEqual z.1 z.2) (basisList A) (basisList A)

def asks (A : Fin s → Mat ℚ d) : ℕ := (queries A (L d) belongs).length

theorem counts (A : Fin s → Mat ℚ d) :
    asks A = s + (basisList A).length * s ∧
    asks A ≤ (N d + 1)*s ∧ trials A ≤ N d ^ 2 := by
  obtain ⟨eq,le,_⟩ := queryCount A (L d) belongs belongs_iff
  refine ⟨eq,le,?_⟩
  unfold trials basisList
  exact pairBudget A (L d) belongs belongs_iff _

theorem sizes {A : Fin s → Mat ℚ d} (h : ∀ i, InputBits (A i) b) :
    WG.Bit.History A (L d) (WG.Bit.amplitude d (L d) * (b+1)) ((N d+1)*s) [] (List.ofFn A) ∧
    ∀ p : Bool → Mat ℚ d, (∀ i, p i ∈ basisList A) →
      ∀ u : List Bool, u.length ≤ L d →
        InputBits (u.map p).prod ((L d * N d * (d*d+1+d) + 1) * (b+1)) :=
  ⟨WG.Bit.selectHistory h _,fun _ m u len => WG.Bit.testedPair h m u len⟩

def scalarCharge (A : Fin s → Mat ℚ d) : ℕ :=
  asks A * queryTariff d + trials A * pairTariff d

theorem chargeBound (A : Fin s → Mat ℚ d) :
    scalarCharge A ≤ price d * (s+1) := by
  obtain ⟨_,q,p⟩ := counts A
  unfold scalarCharge price
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [mul_right_comm (N d + 1)]
    exact Nat.mul_le_mul_right _ (q.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · rw [mul_right_comm (N d ^ 2)]
    apply Nat.mul_le_mul_right
    exact p.trans (by rw [Nat.mul_succ]; omega)

theorem budgets (A : Fin s → Mat ℚ d) (hd : 0 < d) (hs : 0 < s) :
    (verdict A = true ↔ Slow A) ∧
    (basisList A).length ≤ 2^(6*d^3) ∧
    asks A ≤ (2^(6*d^3)+1)*s ∧
    trials A ≤ 2^(12*d^3) ∧
    scalarCharge A ≤ 2^(30*d^3)*(s+1) := by
  obtain ⟨_,ask,num⟩ := counts A
  refine ⟨testGrowth A hd hs,(basisBound A).1.trans (N_tight d hd),?_,
    num.trans (N_sq_tight d hd),(chargeBound A).trans (Nat.mul_le_mul_right _ (price_upper d hd))⟩
  exact ask.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (N_tight d hd) 1))

#check budgets
#print axioms counts
#print axioms sizes
#print axioms chargeBound
#print axioms budgets
end FastLaw
