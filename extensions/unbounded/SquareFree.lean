import GoodWords

namespace InfiniteGrowth
open Finset
noncomputable section

def goodWords (n : ℕ) : Finset (List (Fin 4)) := by
  classical
  exact (univ.image (fun f : Fin n → Fin 4 => List.ofFn f)).filter Good

theorem mem_goodWords {n : ℕ} {w : List (Fin 4)} :
    w ∈ goodWords n ↔ w.length = n ∧ Good w := by
  classical
  rw [goodWords,mem_filter]
  apply and_congr_left
  intro _
  constructor
  · rintro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst n
    exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩

/-- A new square must start at the added letter. Remove the first copy.
    Given the shorter word, the target length determines the removed prefix. -/
theorem recover {w : List (Fin 4)} {c : Fin 4} (hw : Good w) (bad : ¬ Good (c :: w)) :
    ∃ q : List (Fin 4), q.length ≤ w.length ∧ Good q ∧
      q.take (w.length + 1 - q.length) ++ q = c :: w := by
  unfold Good at bad
  push Not at bad
  obtain ⟨a,x,b,hx,e⟩ := bad
  cases a with
  | cons d a =>
    simp only [List.cons_append] at e
    exact False.elim (hw a x b hx (List.cons.inj e).2)
  | nil =>
    cases x with
    | nil => contradiction
    | cons d x =>
      rw [List.nil_append,List.append_assoc,List.cons_append] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      refine ⟨(c::x) ++ b,by simp,hw.right,?_⟩
      have len : (x ++ ((c::x) ++ b)).length + 1 - ((c::x) ++ b).length =
          (c::x).length := by
        rw [List.length_append,List.length_cons]
        omega
      rw [len,List.take_left,List.cons_append]

theorem recurrence (n : ℕ) :
    4 * (goodWords n).card ≤ (goodWords (n+1)).card +
      ∑ j ∈ range (n+1), (goodWords j).card := by
  let E := (univ : Finset (Fin 4)) ×ˢ goodWords n
  let extend := fun p : Fin 4 × List (Fin 4) => p.1 :: p.2
  let rebuild := fun q : List (Fin 4) => q.take (n+1-q.length) ++ q
  let B := (range (n+1)).biUnion goodWords
  have inj : Function.Injective extend := by
    rintro ⟨c,w⟩ ⟨d,v⟩ eq
    exact Prod.ext (List.cons.inj eq).1 (List.cons.inj eq).2
  have card : (E.image extend).card = 4 * (goodWords n).card := by
    rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin]
  have sub : E.image extend ⊆ goodWords (n+1) ∪ B.image rebuild := by
    intro u hu
    obtain ⟨⟨c,w⟩,mem,rfl⟩ := mem_image.mp hu
    obtain ⟨len,hw⟩ := mem_goodWords.mp (mem_product.mp mem).2
    by_cases h : Good (c::w)
    · exact mem_union_left _ (mem_goodWords.mpr ⟨by simp [extend,len],h⟩)
    obtain ⟨q,le,hq,eq⟩ := recover hw h
    rw [len] at le eq
    exact mem_union_right _ (mem_image.mpr ⟨q,mem_biUnion.mpr
      ⟨q.length,mem_range.mpr (Nat.lt_succ_of_le le),mem_goodWords.mpr ⟨rfl,hq⟩⟩,eq⟩)
  rw [← card]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans card_biUnion_le) _))

theorem growth (n : ℕ) : (∑ j ∈ range n, (goodWords j).card) ≤ (goodWords n).card ∧
    2^n ≤ (goodWords n).card := by
  induction n with
  | zero =>
    have mem : [] ∈ goodWords 0 := mem_goodWords.mpr ⟨rfl,good_nil⟩
    exact ⟨by simp,by rw [pow_zero]; exact card_pos.mpr ⟨[],mem⟩⟩
  | succ n ih =>
    have h := recurrence n
    rw [sum_range_succ] at h
    rw [sum_range_succ,pow_succ]
    omega

theorem many (n : ℕ) : ∃ S : Finset (List (Fin 4)), 2^n ≤ S.card ∧
    ∀ w ∈ S, w.length = n ∧ Good w :=
  ⟨goodWords n,(growth n).2,fun _ hw => mem_goodWords.mp hw⟩

#check many
#print axioms mem_goodWords
#print axioms recover
#print axioms recurrence
#print axioms growth
#print axioms many
end
end InfiniteGrowth
