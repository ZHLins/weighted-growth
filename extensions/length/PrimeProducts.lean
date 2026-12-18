import AllOrders

namespace LawBound
open Finset

/-- A rectangular family of distinct orders. The primality hypothesis
    prevents collisions even if the smaller factor is highly composite. -/
theorem prime_products {d X : ℕ} (hX : 3*X ≤ d) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ X < p ∧ p ≤ 2*X) :
    (∑ p ∈ P, (p-1)) * (∑ m ∈ Icc 1 X, m.totient) ≤ ∑ t ∈ orders d, t.totient := by
  let B := P ×ˢ Icc 1 X
  have cop {p m : ℕ} (h : (p,m) ∈ B) : Nat.Coprime p m := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨pr,lt,_⟩ := hp p ha
    obtain ⟨pos,le⟩ := mem_Icc.mp hb
    apply pr.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt pos (le.trans_lt lt)
  let f : ℕ × ℕ → ℕ := fun a => a.1*a.2
  have inj : Set.InjOn f ↑B := by
    rintro ⟨p,m⟩ h ⟨q,n⟩ k eq
    change p*m = q*n at eq
    have pr := (hp p (mem_product.mp h).1).1
    have qr := (hp q (mem_product.mp k).1).1
    have dv : p ∣ q*n := ⟨m,eq.symm⟩
    have ndv : ¬ p ∣ n := by
      obtain ⟨pos,le⟩ := mem_Icc.mp (mem_product.mp k).2
      exact Nat.not_dvd_of_pos_of_lt pos (le.trans_lt (hp p (mem_product.mp h).1).2.1)
    have e := (Nat.prime_dvd_prime_iff_eq pr qr).mp ((pr.dvd_mul.mp dv).resolve_right ndv)
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pr.pos eq)
  have sub : B.image f ⊆ orders d := by
    intro t ht
    obtain ⟨⟨p,m⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨pr,_,le⟩ := hp p ha
    obtain ⟨pos,small⟩ := mem_Icc.mp hb
    refine mem_orders.mpr ⟨p,m,pr.pos,pos,cop h,rfl,?_⟩
    have a := Nat.totient_le p
    have b := Nat.totient_le m
    omega
  calc
    _ = ∑ a ∈ B, (a.1-1)*a.2.totient := by
      rw [show B = P ×ˢ Icc 1 X from rfl, sum_product]
      rw [sum_mul]
      simp only [mul_sum]
    _ = ∑ t ∈ B.image f, t.totient := by
      rw [sum_image inj]
      apply sum_congr rfl
      rintro ⟨p,m⟩ h
      change (p-1)*m.totient = (p*m).totient
      rw [Nat.totient_mul (cop h),Nat.totient_prime (hp p (mem_product.mp h).1).1]
    _ ≤ _ := sum_le_sum_of_subset sub

#check prime_products
#print axioms prime_products
end LawBound
