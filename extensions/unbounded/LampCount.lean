import LampGroup

namespace Lamp
open WG.Rate Finset
noncomputable section
open scoped Classical

def axis (i : ℕ) : H := fun j => if j = i then 1 else 0
def toggle : F := fun x => if x = 0 then 1 else 0

def f : ℕ → G
  | 0 => lamps toggle
  | i+1 => move (axis i)

def wt (i : ℕ) := i+1

theorem wt_pos (i : ℕ) : 1 ≤ wt i := Nat.succ_pos _

theorem letters_eq (n : ℕ) : letters wt n = (range n : Set ℕ) := by
  ext i
  rw [mem_coe,mem_range]
  exact Iff.rfl

theorem letters_finite (n : ℕ) : (letters wt n).Finite := by
  rw [letters_eq]
  exact (range n).finite_toSet

theorem letters_card (n : ℕ) : (letters wt n).ncard = n := by
  rw [letters_eq,Set.ncard_coe_finset,card_range]

theorem lamps_inv (u : F) : (lamps u)⁻¹ = lamps u := by
  apply inv_eq_of_mul_eq_one_right
  rw [lamps_add,twice_lamps,lamps_zero]

theorem move_inv (t : H) : (move t)⁻¹ = move t := by
  apply inv_eq_of_mul_eq_one_right
  rw [move_add,twice,move_zero]

theorem reverse_prod (w : List ℕ) : (w.reverse.map f).prod = (w.map f).prod⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      ih,List.map_cons,List.prod_cons,mul_inv_rev]
    cases i
    · rw [f,lamps_inv]
    · rw [f,move_inv]

/-- Support in the subspace where all coordinates from k onward vanish. -/
def Inside (k : ℕ) (u : F) : Prop :=
  ∀ x : H, ∀ i : ℕ, k ≤ i → x i ≠ 0 → u x = 0

def join (k : ℕ) (u v : F) : F := u + fun x => v (x + axis k)

theorem join_inside {k : ℕ} {u v : F} (hu : Inside k u) (hv : Inside k v) :
    Inside (k+1) (join k u v) := by
  intro x i hi h
  have ne : (x + axis k) i ≠ 0 := by simpa [axis,show i ≠ k by omega] using h
  change u x + v (x + axis k) = 0
  rw [hu _ _ (by omega : k ≤ i) h,hv _ _ (by omega : k ≤ i) ne,add_zero]

theorem join_left {k : ℕ} {u v : F} (hv : Inside k v) {x : H} (hx : x k = 0) :
    join k u v x = u x := by
  change u x + v (x + axis k) = u x
  rw [hv _ k le_rfl (by simp [axis,hx]),add_zero]

theorem join_right {k : ℕ} {u v : F} (hu : Inside k u) {x : H} (hx : x k = 0) :
    join k u v (x + axis k) = v x := by
  change u (x + axis k) + v (x + axis k + axis k) = v x
  rw [hu _ k le_rfl (by simp [axis,hx]),add_assoc,twice,add_zero,zero_add]

theorem join_inj {k : ℕ} {u v u' v' : F} (hu : Inside k u) (hv : Inside k v)
    (hu' : Inside k u') (hv' : Inside k v') (eq : join k u v = join k u' v') :
    u = u' ∧ v = v' := by
  constructor
  · funext x
    by_cases h : x k = 0
    · rw [← join_left (u := u) hv h,eq,join_left hv' h]
    · rw [hu _ k le_rfl h,hu' _ k le_rfl h]
  · funext x
    by_cases h : x k = 0
    · rw [← join_right (v := v) hu h,eq,join_right hu' h]
    · rw [hv _ k le_rfl h,hv' _ k le_rfl h]

/-- A common final translation cancels when the second path is reversed. -/
theorem reflect (k : ℕ) (u v : F) (t : H) :
    lamps u * move t * move (axis k) * (lamps v * move t)⁻¹ =
      lamps (join k u v) * move (axis k) := by
  have cancel : move t * move (axis k) * move t = move (axis k) := by
    rw [move_add,move_add,add_right_comm,twice,zero_add]
  have flip : lamps (fun x => v (x + axis k)) * move (axis k) =
      move (axis k) * lamps v := by
    rw [← shift,mul_assoc _ (move (axis k)) (move (axis k)),move_add,twice,move_zero,mul_one]
  rw [mul_inv_rev,move_inv,lamps_inv,join,← lamps_add,mul_assoc (lamps u) (lamps _),flip]
  simp only [← mul_assoc]
  rw [mul_assoc (lamps u) (move t),mul_assoc (lamps u) (move t * move _),cancel]

/-- Empty paths are allowed during the recursion. The unused budget
    permits a cancelling pair of toggles at the end. -/
def Reach (k : ℕ) (t : H) (u : F) : Prop :=
  Inside k u ∧ ∃ w : List ℕ, (w.map wt).sum + (k+3) ≤ 4 * 2^k ∧
    (w.map f).prod = lamps u * move t

theorem reach_join {k : ℕ} {t : H} {u v : F} (hu : Reach k t u) (hv : Reach k t v) :
    Reach (k+1) (axis k) (join k u v) := by
  obtain ⟨a,w,hw,ew⟩ := hu
  obtain ⟨b,z,hz,ez⟩ := hv
  refine ⟨join_inside a b,w ++ [k+1] ++ z.reverse,?_,?_⟩
  · rw [List.map_append,List.map_append,List.sum_append,List.sum_append,List.map_reverse,
      List.sum_reverse,List.map_singleton,List.sum_singleton,pow_succ]
    change (w.map wt).sum + (k+1+1) + (z.map wt).sum + _ ≤ _
    omega
  · rw [List.map_append,List.map_append,List.prod_append,List.prod_append,reverse_prod,
      List.map_singleton,List.prod_singleton,f,ew,ez,reflect]

theorem configurations (k : ℕ) : ∃ t : H, ∃ S : Finset F, S.card = 2^(2^k) ∧
    ∀ u ∈ S, Reach k t u := by
  induction k with
  | zero =>
    have ne : toggle ≠ 0 := fun h => one_ne_zero (show (1:ZMod 2) = 0 by
      simpa [toggle] using congrFun h 0)
    refine ⟨0,{toggle,0},card_pair ne,?_⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · refine ⟨?_,[0],by decide,by simp [f,move_zero]⟩
      intro x i _ hx
      have h : x ≠ 0 := fun e => hx (by rw [e]; rfl)
      simp [toggle,h]
    · exact ⟨fun _ _ _ _ => rfl,[],by decide,by simp [lamps_zero,move_zero]⟩
  | succ k ih =>
    obtain ⟨t,S,hS,ok⟩ := ih
    let J := fun p : F × F => join k p.1 p.2
    have inj : Set.InjOn J ↑(S ×ˢ S) := by
      rintro ⟨u,v⟩ hp ⟨u',v'⟩ hq e
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨c,d⟩ := mem_product.mp hq
      have pair := join_inj (ok _ a).1 (ok _ b).1 (ok _ c).1 (ok _ d).1 e
      exact Prod.ext pair.1 pair.2
    refine ⟨axis k,(S ×ˢ S).image J,?_,?_⟩
    · rw [card_image_of_injOn inj,card_product,hS,pow_succ 2 k,pow_mul,sq]
    · intro q hq
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hq
      exact reach_join (ok _ (mem_product.mp hp).1) (ok _ (mem_product.mp hp).2)

theorem products_lower (k : ℕ) : 2^(2^k) ≤ (products f wt (4 * 2^k)).ncard := by
  obtain ⟨t,S,hS,ok⟩ := configurations k
  rw [← hS,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun u => lamps u * move t) _ _
    (finiteProducts f wt wt_pos letters_finite _)
  · intro u hu
    obtain ⟨_,w,hw,e⟩ := ok _ hu
    refine ⟨w ++ [0,0],by simp,?_,?_⟩
    · rw [List.map_append,List.sum_append]
      change (w.map wt).sum + 2 ≤ _
      omega
    · rw [List.map_append,List.prod_append,e]
      simp [f,lamps_add,twice_lamps,lamps_zero]
  · intro u _ v _ eq
    exact lamps_injective (mul_right_cancel eq)

#check letters_card
#check products_lower
#print axioms letters_finite
#print axioms letters_card
#print axioms reverse_prod
#print axioms join_inj
#print axioms reflect
#print axioms reach_join
#print axioms configurations
#print axioms products_lower
end
end Lamp
