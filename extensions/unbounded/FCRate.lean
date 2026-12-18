import FCSubgroup
import Cheap

namespace FCGrowth
open WG.Rate

variable {G X : Type} [Group G]

theorem upper (fc : FC G) (f : X → G) (wt : X → ℕ)
    (pos : ∀ x, 1 ≤ wt x) (fin : ∀ n, (letters wt n).Finite) :
    omegaRate (fun n => (products f wt n).ncard) ≤ omegaRate (fun n => (letters wt n).ncard) := by
  classical
  let T := fun n => (fin n).toFinset.toList
  have cover : ∀ n x, wt x ≤ n → x ∈ T n := by
    intro n x hx
    simp only [T,Finset.mem_toList,Set.Finite.mem_toFinset]
    exact hx
  have table (n : ℕ) : (T n).length = (letters wt n).ncard := by
    simp only [T,Finset.length_toList,← Set.ncard_coe_finset,(fin n).coe_toFinset]
  apply WG.Rate.compare _ _ 1
  intro p q hq hp small t ht
  obtain ⟨K,tail⟩ := expensive wt pos T cover p q hq hp (by simpa only [table] using small)
  let S := stock f wt K
  have hs : S.Finite := (fin K).biUnion (fun x _ => fc (f x))
  obtain ⟨C,hC⟩ := lowBound S hs (finite_part fc S hs) t ht
  refine ⟨2*C,fun n => ?_⟩
  obtain ⟨l,mem,num⟩ := tail n
  obtain ⟨lo,size⟩ := hC n
  let m := fun z : List X × G => (z.1.map f).prod * z.2
  have sub : products f wt n ⊆ m '' ((l.toFinset : Set (List X)) ×ˢ low S n) := by
    rintro _ ⟨w,_,bd,rfl⟩
    have eq (w : List X) : WG.Count.total wt w = (w.map wt).sum := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [WG.Count.total,List.map_cons,List.sum_cons,ih]
    obtain ⟨a,ha,e⟩ := collect f wt pos K w n bd
    refine ⟨(_, _),⟨List.mem_toFinset.mpr (mem w ((eq w).trans_le bd)),?_⟩,e.symm⟩
    change ((a.map (part S)).prod).val ∈ low S n
    by_cases h : a = []
    · simp [h,low]
    apply Set.mem_insert_of_mem
    exact ⟨_,⟨a,h,by simpa using ha,rfl⟩,rfl⟩
  have b := (l.toFinset.finite_toSet).prod lo
  have sizes := (Set.ncard_le_ncard sub (b.image m)).trans (Set.ncard_image_le b)
  rw [Set.ncard_prod,Set.ncard_coe_finset] at sizes
  have tt := sizes.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
  rw [pow_one,pow_one,mul_pow,mul_pow]
  apply le_trans (Nat.mul_le_mul_right _ tt)
  rw [mul_mul_mul_comm,mul_mul_mul_comm 2 C]
  exact Nat.mul_le_mul num size

theorem equality (fc : FC G) (f : X → G) (wt : X → ℕ)
    (pos : ∀ x, 1 ≤ wt x) (fin : ∀ n, (letters wt n).Finite) :
    (∀ n, (products f wt n).Finite) ∧
    omegaRate (fun n => (products f wt n).ncard) =
      omegaRate (fun n => (f '' letters wt n).ncard) ∧
    omegaRate (fun n => (f '' letters wt n).ncard) ≤
      omegaRate (fun n => (letters wt n).ncard) := by
  obtain ⟨w,p,fw,count,mul⟩ := reduceLabels f wt pos fin
  have up := upper fc (fun y : Set.range f => y.val) w p fw
  have prod := finiteProducts f wt pos fin
  refine ⟨prod,le_antisymm ?_ ?_,?_⟩
  · simpa only [mul,count] using up
  · exact mono (fun n => Set.ncard_le_ncard (singletons f wt n) (prod n))
  · exact mono (fun n => Set.ncard_image_le (fin n))

#check equality
#print axioms upper
#print axioms equality
end FCGrowth
