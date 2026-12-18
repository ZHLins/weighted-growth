import BoxPairs

/- A second-moment estimate for products in the positive square.
   Coprimality is not needed for the upper bound. -/
namespace LawBound
open Finset

namespace Collision

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

/-- Products ab=cd with a ≤ c are covered by these parameter boxes.
    The reduced ratio a/c is x/y, with a=xg, b=yh, c=yg and d=xh. -/
def layer (n y : ℕ) : Finset Quad :=
  ((Icc 1 y) ×ˢ ((Icc 1 (n/y)) ×ˢ (Icc 1 (n/y)))).image
    (fun p => ((p.1*p.2.1,y*p.2.2),(y*p.2.1,p.1*p.2.2)))

def cover (n : ℕ) : Finset Quad := (Icc 1 n).biUnion (layer n)

theorem cover_card (n : ℕ) : (cover n).card ≤ n * ∑ j ∈ Icc 1 n, n / j := by
  unfold cover
  apply card_biUnion_le.trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold layer
  apply card_image_le.trans
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem ordered {n a b c d : ℕ} (ha : 1 ≤ a) (hb : b ∈ Icc 1 n)
    (hc : c ∈ Icc 1 n) (ac : a ≤ c) (eq : a*b = c*d) :
    ((a,b),(c,d)) ∈ cover n := by
  let g := Nat.gcd a c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
  obtain ⟨x,y,hxy,hax,hcy⟩ := Nat.exists_coprime a c
  change a = x * g at hax
  change c = y * g at hcy
  have hx : 0 < x := Nat.pos_of_mul_pos_right (hax ▸ ha : 0 < x*g)
  have hy : 0 < y := Nat.pos_of_mul_pos_right (hcy ▸ (mem_Icc.mp hc).1 : 0 < y*g)
  have le : x ≤ y := Nat.le_of_mul_le_mul_right (by rw [← hax,← hcy];exact ac) hg
  have cross : x*b = y*d := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_right_comm x b g,mul_right_comm y d g,← hax,← hcy,eq]
  have dvd : y ∣ b := hxy.symm.dvd_of_dvd_mul_left (by rw [cross];exact dvd_mul_right _ _)
  obtain ⟨h,hb'⟩ := dvd
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hb' ▸ (mem_Icc.mp hb).1 : 0 < y*h)
  have hd' : d = x*h := by
    apply Nat.eq_of_mul_eq_mul_left hy
    rw [← cross,hb',mul_left_comm]
  have cg : y*g ≤ n := hcy ▸ (mem_Icc.mp hc).2
  have bh : y*h ≤ n := hb' ▸ (mem_Icc.mp hb).2
  have yn : y ≤ n := (Nat.le_mul_of_pos_right y hg).trans cg
  have gn : g ≤ n/y := (Nat.le_div_iff_mul_le hy).mpr (by rw [mul_comm];exact cg)
  have hn : h ≤ n/y := (Nat.le_div_iff_mul_le hy).mpr (by rw [mul_comm];exact bh)
  refine mem_biUnion.mpr ⟨y,mem_Icc.mpr ⟨hy,yn⟩,?_⟩
  refine mem_image.mpr ⟨(x,g,h),mem_product.mpr ⟨mem_Icc.mpr ⟨hx,le⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hg,gn⟩,mem_Icc.mpr ⟨hh,hn⟩⟩⟩,?_⟩
  exact Prod.ext (Prod.ext hax.symm hb'.symm) (Prod.ext hcy.symm hd'.symm)

def fiber (n t : ℕ) : Finset (ℕ × ℕ) := (boxPairs n).filter (fun a => a.1*a.2 = t)

theorem square (n : ℕ) (T : Finset ℕ) :
    (∑ t ∈ T, (repCount n t)^2) =
    (T.biUnion (fun t => fiber n t ×ˢ fiber n t)).card := by
  rw [card_biUnion]
  · apply sum_congr rfl
    intro t _
    rw [card_product,pow_two]
    rfl
  · intro t _ s _ ne
    apply disjoint_left.mpr
    intro p ht hs
    exact ne ((mem_filter.mp (mem_product.mp ht).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hs).1).2)

theorem subset (n : ℕ) (T : Finset ℕ) :
    (T.biUnion (fun t => fiber n t ×ˢ fiber n t)) ⊆
      cover n ∪ (cover n).image Prod.swap := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hp
  obtain ⟨ab,cd⟩ := mem_product.mp ht
  obtain ⟨ab',ht1⟩ := mem_filter.mp ab
  obtain ⟨cd',ht2⟩ := mem_filter.mp cd
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ab').1
  obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp cd').1
  apply mem_union.mpr
  rcases le_total a c with ac | ca
  · exact Or.inl (ordered (mem_Icc.mp ha).1 hb hc ac (ht1.trans ht2.symm))
  · exact Or.inr (mem_image.mpr ⟨((c,d),(a,b)),
      ordered (mem_Icc.mp hc).1 hd ha ca (ht2.trans ht1.symm),rfl⟩)

end Collision

/-- The sum of squared product multiplicities is at most twice n times
    the divisor summatory function. -/
theorem collision (n : ℕ) (T : Finset ℕ) :
    (∑ t ∈ T, (repCount n t)^2) ≤ 2*n*∑ j ∈ Icc 1 n, n/j := by
  rw [Collision.square,mul_assoc,two_mul]
  apply (card_le_card (Collision.subset n T)).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (Collision.cover_card n) (card_image_le.trans (Collision.cover_card n))

#check collision
#print axioms Collision.ordered
#print axioms Collision.square
#print axioms collision
end LawBound
