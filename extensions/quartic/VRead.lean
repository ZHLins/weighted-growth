import VScan

namespace FastLaw.TM

open WG.Tape WG.Gen WG.Input
variable {ι : Type} {b n d : ι → ℕ} {x y t : ι → Bits}

/-- The field boundary invariant is only an input specification. The
compiled loop peels one packet at a time, without receiving the witnesses. -/
theorem V.skipFields (a : V b x y) (count : V b x (fun i => un (n i)))
    (spec : ∀ i, ∃ l : List Bits, l.length = n i ∧ y i = l.flatMap digits ++ t i) :
    V b x t := by
  choose l len eq using spec
  let state := fun i k => ((l i).drop k).flatMap digits ++ t i
  have start : V b x (fun i => state i 0) := a.congr fun i => by simp [state,eq i]
  have size : Sized (subB b n) (fun j => state j.val.1 j.val.2) := by
    refine Lin.mono (a.dst.sub (fun j : Ix n => j.val.1)) ?_
    intro j
    obtain ⟨⟨i,k⟩,_⟩ := j
    change (state i k).length ≤ (y i).length
    have e : ((l i).take k).flatMap digits ++ state i k = y i := by
      unfold state
      rw [eq i,← List.append_assoc,← List.flatMap_append,List.take_append_drop]
    rw [← e]
    conv_rhs => rw [List.length_append]
    exact Nat.le_add_left _ _
  have finish : V b x (fun i => state i (n i)) := by
    refine count.scan (s:=state) start size ?_
    intro κ j k u lt _ _ v
    have h (i : κ) : k i < (l (j i)).length := by rw [len]; exact lt i
    have q := v.congr (z:=fun i => digits ((l (j i))[k i]'(h i)) ++ state (j i) (k i+1))
      (fun i => by unfold state; rw [List.drop_eq_getElem_cons (h i),List.flatMap_cons,List.append_assoc])
    exact q.splitR
  exact finish.congr fun i => by simp [state, List.drop_eq_nil_of_le (len i).le]

theorem V.readCell {M : (i : ι) → Row (d i)} {p q : (i : ι) → Fin (d i)}
    (a : V b x (fun i => (row (d i)).send (M i) ++ t i))
    (dim : V b x (fun i => un (d i))) (r : V b x (fun i => un (p i).val))
    (c : V b x (fun i => un (q i).val)) (sq : Lin b (fun i => d i * d i)) :
    V b x (fun i => (M i (p i) (q i)).p) ∧
    V b x (fun i => (M i (p i) (q i)).n) ∧
    V b x (fun i => (M i (p i) (q i)).d) := by
  let z := fun i => M i (p i) (q i)
  let three := V.const a.src (un 3)
  have offset : Lin b (fun i => (p i).val * (d i * 3)) := by
    refine (sq.rscale 3).mono (fun i => ?_)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (p i).isLt.le)
  have cnt := (r.mul (dim.mul three (dim.dst.number.rscale 3)) offset).add
    (c.mul three (c.dst.number.rscale 3))
  choose l s len eq using fun i => Read.beforeCell (M i) (p i) (q i)
  have h := a.skipFields cnt (t:=fun i => scalarSend (z i) ++ (s i ++ t i))
    (fun i => ⟨l i,len i,by rw [eq i];simp only [z,List.append_assoc]⟩)
  simp only [scalarSend,List.append_assoc] at h
  exact ⟨h.splitL,h.splitR.splitL,h.splitR.splitR.splitL⟩

theorem V.readNext {M : (i : ι) → Row (d i)}
    (a : V b x (fun i => (row (d i)).send (M i) ++ t i))
    (dim : V b x (fun i => un (d i))) (sq : Lin b (fun i => d i * d i)) : V b x t := by
  refine a.skipFields (dim.mul (dim.mul (V.const a.src (un 3))
    (dim.dst.number.rscale 3)) ((sq.rscale 3).mono fun i => (Nat.mul_assoc ..).symm.le)) fun i => ?_
  obtain ⟨l,e,f⟩ := Read.rowFields (M i)
  exact ⟨l,e,by rw [f]⟩

variable {l : (i : ι) → List (Row (d i))}

/-- Count and skip complete matrices, freezing the cursor at the explicit end marker. -/
theorem V.walkRows (a : V b x (fun i => encode (d i) (l i)))
    (dim : V b x (fun i => un (d i))) (count : V b x (fun i => un (n i)))
    (sq : Lin b (fun i => d i * d i)) :
    V b x (fun i => duo (encode (d i) ((l i).drop (n i))) (un (min (n i) (l i).length))) := by
  let state := fun i k => duo (encode (d i) ((l i).drop k)) (un (min k (l i).length))
  have raw : Sized (subB b n) (fun j => encode (d j.val.1) ((l j.val.1).drop j.val.2)) :=
    Lin.mono (a.dst.sub (fun j : Ix n => j.val.1)) (fun _ => Read.drop_bound ..)
  have ct : Lin (subB b n) (fun j => min j.val.2 (l j.val.1).length) :=
    Lin.mono (count.dst.number.sub (fun j : Ix n => j.val.1))
      (fun j => (min_le_left _ _).trans j.property.le)
  refine count.scan (s:=state) ?_ (raw.duo ct.unary) ?_
  · simpa only [state,List.drop_zero,Nat.zero_min] using a.pair (V.const a.src (un 0))
  intro κ j k u _ env idx v
  have more : V (fun i => b (j i)) u (fun i => [decide (k i < (l (j i)).length)]) := by
    apply v.fst.head.congr
    intro i
    by_cases h : k i < (l (j i)).length
    · rw [List.drop_eq_getElem_cons h,decide_eq_true h]
      rfl
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h),decide_eq_false h]
      rfl
  apply more.ite
  · let S := {i // decide (k i < (l (j i)).length) = true}
    have h (i : S) : k i.val < (l (j i.val)).length := of_decide_eq_true i.property
    let M := fun i : S => (l (j i.val))[k i.val]'(h i)
    let t := fun i : S => encode (d (j i.val)) ((l (j i.val)).drop (k i.val+1))
    have split := (v.fst.sub (fun i : S => i.val)).congr
      (z:=fun i => true :: ((row (d (j i.val))).send (M i) ++ t i))
      (fun i => by rw [List.drop_eq_getElem_cons (h i)]; rfl)
    have next := split.tail.readNext ((dim.weaken j env).sub (fun i : S => i.val))
      (sq.sub (fun i : S => j i.val))
    have plus := (idx.add (V.const idx.src (un 1))).sub (fun i : S => i.val)
    apply (next.pair plus).congr
    intro i
    unfold state
    rw [min_eq_left (show k i.val+1 ≤ (l (j i.val)).length from h i)]
  · apply (v.sub Subtype.val).congr
    intro i
    have le := Nat.le_of_not_lt (of_decide_eq_false i.property)
    simp [state,List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le (le.trans (Nat.le_succ _)),
      min_eq_right le,min_eq_right (le.trans (Nat.le_succ _))]

theorem V.numRows (a : V b x (fun i => encode (d i) (l i)))
    (dim : V b x (fun i => un (d i))) (sq : Lin b (fun i => d i * d i)) : V b x (fun i => un (l i).length) :=
  (a.walkRows dim a.length sq).snd.congr fun _ => congrArg un (min_eq_right (len_le _ _))

theorem V.matrixFields {s : ι → ℕ} {M : (i : ι) → Fin (s i) → Row (d i)}
    {j : (i : ι) → Fin (s i)} {p q : (i : ι) → Fin (d i)}
    (a : V b x (fun i => encode (d i) (List.ofFn (M i)))) (dim : V b x (fun i => un (d i)))
    (idx : V b x (fun i => un (j i).val)) (r : V b x (fun i => un (p i).val))
    (c : V b x (fun i => un (q i).val)) (sq : Lin b (fun i => d i * d i)) :
    V b x (fun i => (M i (j i) (p i) (q i)).p) ∧
    V b x (fun i => (M i (j i) (p i) (q i)).n) ∧
    V b x (fun i => (M i (j i) (p i) (q i)).d) := by
  let t := fun i => encode (d i) ((List.ofFn (M i)).drop ((j i).val+1))
  have v := (a.walkRows dim idx sq).fst.congr
    (z:=fun i => true :: ((row (d i)).send (M i (j i)) ++ t i)) (fun i => by
      rw [List.drop_eq_getElem_cons (show (j i).val < (List.ofFn (M i)).length by simp)]
      simp [encode,t])
  exact v.tail.readCell (p:=p) (q:=q) (M:=fun i => M i (j i)) dim r c sq

#print axioms V.walkRows
#print axioms V.numRows
#print axioms V.matrixFields
#print axioms V.skipFields
#print axioms V.readCell
#print axioms V.readNext
end FastLaw.TM
