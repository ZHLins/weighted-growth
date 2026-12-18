import LocalAction

namespace InfiniteGrowth
noncomputable section

/-- Three copies of the space for the four-letter example. -/
abbrev BinarySpace (K : Type) [Zero K] := Space K × (Fin 2 → Space K)

def bitPair : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

def code (q : List (Fin 4)) : List (Fin 2) :=
  q.flatMap (fun i => [(bitPair.symm i).1, (bitPair.symm i).2])

theorem code_nil : code [] = [] := rfl

theorem code_pair (a b : Fin 2) (q : List (Fin 4)) :
    code (bitPair (a,b) :: q) = a :: b :: code q := by
  simp [code]

theorem code_length (q : List (Fin 4)) : (code q).length = 2*q.length := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    obtain ⟨⟨a,b⟩,rfl⟩ := bitPair.surjective i
    rw [code_pair,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem decode_even (w : List (Fin 2)) (even : 2 ∣ w.length) : ∃ q, code q = w := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨[], rfl⟩
  | singleton a => simp at even
  | cons_cons a b w ih _ =>
    rw [List.length_cons,List.length_cons] at even
    obtain ⟨q,rfl⟩ := ih (by omega)
    exact ⟨_,code_pair a b q⟩

variable (K : Type) [Field K]

/-- Reading a pair of bits on the first component applies the operator
    indexed by that pair. The other two components retain a pending bit. -/
def binary (b : Fin 2) : Module.End K (BinarySpace K) where
  toFun x := (x.2 b,fun i => localFamily K (bitPair (i,b)) x.1)
  map_add' x y := by simp; rfl
  map_smul' r x := by simp; rfl

theorem binary_root (b : Fin 2) (x : BinarySpace K) : (binary K b x).1 = x.2 b := rfl

theorem binary_side (b i : Fin 2) (x : BinarySpace K) :
    (binary K b x).2 i = localFamily K (bitPair (i,b)) x.1 := rfl

theorem code_root (q : List (Fin 4)) (x : BinarySpace K) :
    (((code q).map (binary K)).prod x).1 = (q.map (localFamily K)).prod x.1 := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    obtain ⟨⟨a,b⟩,rfl⟩ := bitPair.surjective i
    rw [code_pair,List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      List.prod_cons,mul_apply_eq_comp,binary_root,mul_apply_eq_comp,binary_side,ih,
      mul_apply_eq_comp]

/-- Two copies of a word always decode to a whole number of letters. -/
theorem binary_fourth_root (w : List (Fin 2)) (hw : w ≠ []) (x : BinarySpace K) :
    (((w.map (binary K)).prod ^ 4) x).1 = 0 := by
  obtain ⟨q,hq⟩ := decode_even (w ++ w) (by rw [List.length_append]; omega)
  have ne : q ≠ [] := by
    have len := congrArg List.length hq
    rw [code_length,List.length_append] at len
    have pos := List.length_pos_of_ne_nil hw
    rintro rfl
    rw [List.length_nil] at len
    omega
  have e : (w.map (binary K)).prod ^ 2 = ((code q).map (binary K)).prod := by
    rw [hq,List.map_append,List.prod_append,sq]
  change (((w.map (binary K)).prod ^ (2*2 : ℕ)) x).1 = 0
  rw [pow_mul,e,sq,mul_apply_eq_comp,code_root,code_root,
    ← mul_apply_eq_comp,← sq,local_word_square K q ne]
  rfl

/-- The other components are killed by the same fourth-power argument
    applied to the cyclic rotation of the word. -/
theorem binary_fifth (w : List (Fin 2)) (hw : w ≠ []) :
    (w.map (binary K)).prod ^ 5 = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rw [pow_succ,mul_apply_eq_comp,binary_fourth_root K w hw]
    rfl
  · funext i
    cases w with
    | nil => contradiction
    | cons b t =>
      have rot : (t.map (binary K)).prod * (binary K b * (t.map (binary K)).prod) ^ 4 =
          ((t ++ [b]).map (binary K)).prod ^ 4 * (t.map (binary K)).prod := by
        rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_pow_mul]
      rw [List.map_cons,List.prod_cons,pow_succ',mul_assoc,mul_apply_eq_comp,binary_side,
        rot,mul_apply_eq_comp,binary_fourth_root K _ (by simp),map_zero]
      rfl

/-- A fixed input is killed by every sufficiently long word. -/
theorem binary_local (x : BinarySpace K) :
    ∃ n : ℕ, ∀ w : List (Fin 2), n ≤ w.length → (w.map (binary K)).prod x = 0 := by
  let size (z : Space K) := z.support.sup List.length
  let n := size x.1 + size (x.2 0) + size (x.2 1) + 1
  have root (w : List (Fin 2)) (hw : 2*n ≤ w.length) :
      ((w.map (binary K)).prod x).1 = 0 := by
    by_cases e : 2 ∣ w.length
    · obtain ⟨q,rfl⟩ := decode_even w e
      rw [code_root]
      rw [code_length] at hw
      apply longer_kills
      change size x.1 < q.length
      unfold n at hw
      omega
    · obtain h | ⟨v,b,h⟩ := List.eq_nil_or_concat w
      · simp [h] at e
      rw [List.concat_eq_append] at h
      subst w
      rw [List.length_append,List.length_singleton] at hw e
      obtain ⟨q,rfl⟩ := decode_even v (by omega)
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
        mul_apply_eq_comp,code_root,binary_root]
      rw [code_length] at hw
      apply longer_kills
      change size (x.2 b) < q.length
      unfold n at hw
      fin_cases b <;> simp <;> omega
  refine ⟨2*n+1,fun w hw => ?_⟩
  apply Prod.ext
  · exact root w (by omega)
  · funext i
    cases w with
    | nil => simp at hw
    | cons b t =>
      rw [List.length_cons] at hw
      rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,binary_side,root t (by omega),map_zero]
      rfl

#check binary_fifth
#check binary_local
#print axioms code_length
#print axioms decode_even
#print axioms code_root
#print axioms binary_fourth_root
#print axioms binary_fifth
#print axioms binary_local
end
end InfiniteGrowth
