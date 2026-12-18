import FullLength

namespace LawBound

/-- One admissible ordered factorization per selected order. -/
def OrderCertificate (d N : ℕ) : Prop :=
  ∃ T : Finset ℕ, ∃ w : ℕ → ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    Nat.Coprime m n ∧ m * n = t ∧ w t * m.totient + n.totient ≤ d) ∧
    N ≤ ∑ t ∈ T, t.totient * w t

/-- With the first factor fixed, spend the remaining dimension on copies of it. -/
def splitWeight (d : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  (d - (t / f t).totient) / (f t).totient

theorem certifySplit (d N : ℕ) (T : Finset ℕ) (f : ℕ → ℕ)
    (ok : ∀ t ∈ T, 0 < f t ∧ 0 < t / f t ∧ Nat.Coprime (f t) (t / f t) ∧
      f t * (t / f t) = t ∧ splitWeight d f t * (f t).totient + (t / f t).totient ≤ d)
    (val : N ≤ ∑ t ∈ T, t.totient * splitWeight d f t) : OrderCertificate d N :=
  ⟨T,splitWeight d f,fun t ht => ⟨f t,t / f t,ok t ht⟩,val⟩

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

theorem orderCertificate2 : OrderCertificate 2 2 :=
  certifySplit 2 2 {1, 2} (fun _ => 1) (by decide +kernel) (by decide +kernel)

theorem orderCertificate3 : OrderCertificate 3 10 :=
  certifySplit 3 10 {1, 2, 3, 4, 6} (fun _ => 1) (by decide +kernel) (by decide +kernel)

theorem orderCertificate4 : OrderCertificate 4 22 :=
  certifySplit 4 22 {1, 2, 3, 4, 6, 12}
    (fun t => if t = 12 then 3 else 1) (by decide +kernel) (by decide +kernel)

theorem orderCertificate5 : OrderCertificate 5 42 :=
  certifySplit 5 42 {1, 2, 3, 4, 5, 6, 8, 10, 12}
    (fun _ => 1) (by decide +kernel) (by decide +kernel)

theorem orderCertificate6 : OrderCertificate 6 98 :=
  certifySplit 6 98 {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30}
    (fun t => if t = 20 then 4 else if t ≥ 15 then 3 else 1)
    (by decide +kernel) (by decide +kernel)

theorem orderCertificate10 : OrderCertificate 10 682 :=
  certifySplit 10 682
    {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30,
      35, 36, 40, 42, 45, 48, 56, 60, 70, 72, 84, 90}
    (fun t => if t ∈ ({15, 21, 24, 30, 42, 48, 60} : Finset ℕ) then 3
      else if t ∈ ({20, 28, 36} : Finset ℕ) then 4
      else if t ∈ ({35, 40, 45, 70, 90} : Finset ℕ) then 5
      else if t = 56 ∨ t = 84 then 7 else if t = 72 then 8 else 1)
    (by decide +kernel) (by decide +kernel)

#print OrderCertificate
#check orderCertificate10
#print axioms certifySplit
#print axioms orderCertificate2
#print axioms orderCertificate3
#print axioms orderCertificate4
#print axioms orderCertificate5
#print axioms orderCertificate6
#print axioms orderCertificate10
end LawBound
