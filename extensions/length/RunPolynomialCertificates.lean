import FiniteBalls

namespace LawBound

/- Sufficient lists of orders, with explicit coprime factorizations. No assertion
   of exhaustiveness is needed. All numerical checks reduce in the kernel. -/
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

theorem certificate3 :
    ∃ T : Finset ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ 3) ∧ 8 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1, 2, 3, 4, 6}, ?_, by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩

#check certificate3
#print axioms certificate3

theorem certificate4 :
    ∃ T : Finset ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ 4) ∧ 12 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1, 2, 3, 4, 6, 12}, ?_, by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩
  · exact ⟨4, 3, by decide +kernel⟩

#check certificate4
#print axioms certificate4

theorem certificate5 :
    ∃ T : Finset ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ 5) ∧ 24 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1, 2, 3, 4, 5, 6, 8, 10, 12}, ?_, by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨5, 1, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩
  · exact ⟨8, 1, by decide +kernel⟩
  · exact ⟨10, 1, by decide +kernel⟩
  · exact ⟨12, 1, by decide +kernel⟩

#check certificate5
#print axioms certificate5

theorem certificate6 :
    ∃ T : Finset ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ 6) ∧ 56 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30}, ?_, by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨5, 1, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩
  · exact ⟨8, 1, by decide +kernel⟩
  · exact ⟨10, 1, by decide +kernel⟩
  · exact ⟨12, 1, by decide +kernel⟩
  · exact ⟨5, 3, by decide +kernel⟩
  · exact ⟨5, 4, by decide +kernel⟩
  · exact ⟨8, 3, by decide +kernel⟩
  · exact ⟨10, 3, by decide +kernel⟩

#check certificate6
#print axioms certificate6

theorem certificate10 :
    ∃ T : Finset ℕ, (∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ 10) ∧ 352 ≤ ∑ t ∈ T, t.totient := by
  refine ⟨{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 48, 56, 60, 70, 72, 84, 90}, ?_, by decide +kernel⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨5, 1, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩
  · exact ⟨7, 1, by decide +kernel⟩
  · exact ⟨8, 1, by decide +kernel⟩
  · exact ⟨9, 1, by decide +kernel⟩
  · exact ⟨10, 1, by decide +kernel⟩
  · exact ⟨12, 1, by decide +kernel⟩
  · exact ⟨14, 1, by decide +kernel⟩
  · exact ⟨15, 1, by decide +kernel⟩
  · exact ⟨16, 1, by decide +kernel⟩
  · exact ⟨18, 1, by decide +kernel⟩
  · exact ⟨20, 1, by decide +kernel⟩
  · exact ⟨7, 3, by decide +kernel⟩
  · exact ⟨24, 1, by decide +kernel⟩
  · exact ⟨7, 4, by decide +kernel⟩
  · exact ⟨30, 1, by decide +kernel⟩
  · exact ⟨7, 5, by decide +kernel⟩
  · exact ⟨9, 4, by decide +kernel⟩
  · exact ⟨8, 5, by decide +kernel⟩
  · exact ⟨14, 3, by decide +kernel⟩
  · exact ⟨9, 5, by decide +kernel⟩
  · exact ⟨16, 3, by decide +kernel⟩
  · exact ⟨8, 7, by decide +kernel⟩
  · exact ⟨20, 3, by decide +kernel⟩
  · exact ⟨14, 5, by decide +kernel⟩
  · exact ⟨9, 8, by decide +kernel⟩
  · exact ⟨12, 7, by decide +kernel⟩
  · exact ⟨18, 5, by decide +kernel⟩

#check certificate10
#print axioms certificate10

end LawBound
