import BoxPairs

namespace LawBound
open Finset

/-- Each row contains at least one complete period of reduced residues. -/
theorem box_lower (n : ℕ) : n^2 ≤ 12 * (boxPairs n).card := by
  refine (totient_quadratic n).trans (Nat.mul_le_mul_left _ ?_)
  rw [boxPairs,card_filter,sum_product]
  apply sum_le_sum
  intro m hm
  change m.totient ≤ ∑ b ∈ Icc 1 n, if m.Coprime b then 1 else 0
  rw [← card_filter,← Nat.filter_coprime_Ico_eq_totient m 1]
  apply card_le_card
  intro b hb
  obtain ⟨e,h⟩ := mem_filter.mp hb
  obtain ⟨lo,hi⟩ := mem_Ico.mp e
  have le := (mem_Icc.mp hm).2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,h⟩

/-- A row of small totient is either among the first floor(n/72) rows,
    or is covered by at most 72 periods, each of size less than n/5184. -/
theorem light_rows (n : ℕ) :
    72 * ((boxPairs n).filter (fun a => 5184 * a.1.totient < n)).card ≤ 2*n^2 := by
  have upper :
      72 * ((boxPairs n).filter (fun a => 5184 * a.1.totient < n)).card ≤
      ∑ m ∈ Icc 1 n, ((if m ≤ n/72 then 72*n else 0) + n) := by
    rw [boxPairs,filter_filter,card_filter,sum_product,mul_sum]
    apply sum_le_sum
    intro m hm
    change 72 * (∑ b ∈ Icc 1 n, if m.Coprime b ∧ 5184 * m.totient < n then 1 else 0) ≤ _
    by_cases low : 5184 * m.totient < n
    · simp only [low,and_true,← card_filter]
      by_cases small : m ≤ n/72
      · have b := card_filter_le (Icc 1 n) (Nat.Coprime m)
        rw [Nat.card_Icc,Nat.add_sub_cancel] at b
        rw [ite_eq_left small]
        exact (Nat.mul_le_mul_left 72 b).trans (Nat.le_add_right _ _)
      · have pos : 0 < m := (mem_Icc.mp hm).1
        have lt : n/m < 72 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
        have b := Nat.Ico_filter_coprime_le 1 n pos.ne'
        rw [show Ico 1 (1+n) = Icc 1 n by ext x; simp only [mem_Ico,mem_Icc]; omega] at b
        have c := b.trans (Nat.mul_le_mul_left _ (show n/m + 1 ≤ 72 by omega))
        rw [ite_eq_right small]
        omega
    · simp [low]
  have trunc : (Icc 1 n).filter (fun m => m ≤ n/72) = Icc 1 (n/72) := by
    ext m
    simp only [mem_filter,mem_Icc]
    omega
  rw [sum_add_distrib,← sum_filter,trunc,sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl),Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.add_sub_cancel] at upper
  have head := Nat.mul_le_mul_right n (Nat.mul_div_le n 72)
  nlinarith

/-- After dropping rows and columns of small totient, a positive fraction
    of the entire square remains. -/
theorem heavy_card (n : ℕ) : n^2 ≤ 36 * ((boxPairs n).filter
    (fun a => n ≤ 5184 * a.1.totient ∧ n ≤ 5184 * a.2.totient)).card := by
  let A := (boxPairs n).filter (fun a => 5184 * a.1.totient < n)
  let B := (boxPairs n).filter (fun a => 5184 * a.2.totient < n)
  let H := (boxPairs n).filter (fun a =>
    n ≤ 5184 * a.1.totient ∧ n ≤ 5184 * a.2.totient)
  have sym : B.card ≤ A.card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨a,b⟩ h
    obtain ⟨hbox,low⟩ := mem_filter.mp h
    obtain ⟨hp,co⟩ := mem_filter.mp hbox
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,co.symm⟩,low⟩
  have incl : boxPairs n ⊆ H ∪ (A ∪ B) := by
    intro p hp
    by_cases a : 5184 * p.1.totient < n
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,a⟩))
    by_cases b : 5184 * p.2.totient < n
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,le_of_not_gt a,le_of_not_gt b⟩)
  have cover := (card_le_card incl).trans ((card_union_le H (A ∪ B)).trans
    (Nat.add_le_add_left (card_union_le A B) _))
  have low : 72 * A.card ≤ 2*n^2 := light_rows n
  have total := box_lower n
  change n^2 ≤ 36 * H.card
  omega

theorem heavy_pairs (n : ℕ) :
    n^4 ≤ 967458816 * ∑ a ∈ boxPairs n, a.1.totient * a.2.totient := by
  let H := (boxPairs n).filter (fun a =>
    n ≤ 5184 * a.1.totient ∧ n ≤ 5184 * a.2.totient)
  have sub : H ⊆ boxPairs n := filter_subset _ _
  have weight : H.card * n^2 ≤
      5184^2 * ∑ a ∈ H, a.1.totient * a.2.totient := by
    rw [mul_sum,← sum_const_nat (f := fun _ : ℕ × ℕ => n^2) (fun _ _ => rfl)]
    apply sum_le_sum
    intro a ha
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    rw [sq,sq,mul_mul_mul_comm 5184 5184]
    exact Nat.mul_le_mul h₁ h₂
  calc
    n^4 = (n^2) * (n^2) := by ring
    _ ≤ 36 * H.card * n^2 := Nat.mul_le_mul_right _ (heavy_card n)
    _ = 36 * (H.card * n^2) := mul_assoc _ _ _
    _ ≤ 36 * (5184^2 * ∑ a ∈ H, a.1.totient * a.2.totient) := Nat.mul_le_mul_left _ weight
    _ = 967458816 * ∑ a ∈ H, a.1.totient * a.2.totient := by rw [← mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

#check heavy_pairs
#print axioms box_lower
#print axioms light_rows
#print axioms heavy_card
#print axioms heavy_pairs
end LawBound
