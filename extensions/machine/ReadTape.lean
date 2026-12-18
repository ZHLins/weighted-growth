import Collection
import Control

namespace FastLaw.TM

open WG.Tape WG.Gen WG.Input
variable {ι : Type} {b n d : ι → ℕ} {x y t : ι → Bits}

/-- The field boundary invariant is only an input specification. The
compiled loop peels one packet at a time, without receiving the witnesses. -/
theorem F.skipFields (a : F b x y) (count : F b x (fun i => un (n i)))
    (spec : ∀ i, ∃ l : List Bits, l.length = n i ∧ y i = l.flatMap digits ++ t i) :
    F b x t := by
  choose l len eq using spec
  let V := fun i k => ((l i).drop k).flatMap digits ++ t i
  have start : F b x (fun i => V i 0) := a.congr fun i => by simp [V,eq i]
  have size : Fits (subB b n) (fun j => V j.val.1 j.val.2) := by
    refine Small.mono (a.dst.sub (fun j : Ix n => j.val.1)) ?_
    intro j
    obtain ⟨⟨i,k⟩,_⟩ := j
    change (V i k).length ≤ (y i).length
    have e : ((l i).take k).flatMap digits ++ V i k = y i := by
      unfold V
      rw [eq i,← List.append_assoc,← List.flatMap_append,List.take_append_drop]
    rw [← e]
    conv_rhs => rw [List.length_append]
    exact Nat.le_add_left _ _
  have finish : F b x (fun i => V i (n i)) := by
    refine count.scan (s:=V) start size ?_
    intro κ j k u lt _ _ v
    have h (i : κ) : k i < (l (j i)).length := by rw [len]; exact lt i
    have q := v.congr (z:=fun i => digits ((l (j i))[k i]'(h i)) ++ V (j i) (k i+1))
      (fun i => by unfold V; rw [List.drop_eq_getElem_cons (h i),List.flatMap_cons,List.append_assoc])
    exact q.splitR
  exact finish.congr fun i => by simp [V, List.drop_eq_nil_of_le (len i).le]

namespace Read

def Fields (n : ℕ) (v : Bits) := ∃ l : List Bits, l.length = n ∧ v = l.flatMap digits

private theorem vectorFields {A : Type} {c : Packet A} {m : ℕ} (h : ∀ a, Fields m (c.send a))
    (n : ℕ) (v : Fin n → A) : Fields (n*m) (vecSend c n v) := by
  induction n with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ n ih =>
    obtain ⟨l,e,f⟩ := h (v 0)
    obtain ⟨r,u,s⟩ := ih (fun i => v i.succ)
    exact ⟨l++r,by rw [List.length_append,e,u,Nat.succ_mul,add_comm],
      by rw [vecSend,f,s,List.flatMap_append]⟩

private theorem before {A : Type} {c : Packet A} {m : ℕ} (h : ∀ a, Fields m (c.send a))
    {n : ℕ} (v : Fin n → A) (j : Fin n) :
    ∃ l : List Bits, ∃ t, l.length = j.val*m ∧
      vecSend c n v = l.flatMap digits ++ (c.send (v j) ++ t) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨[],vecSend c n (fun i => v i.succ),by simp,by rw [vecSend];rfl⟩
    obtain ⟨p,e,f⟩ := h (v 0)
    obtain ⟨l,t,u,s⟩ := ih (fun i => v i.succ) k
    exact ⟨p++l,t, by rw [List.length_append,e,u,Fin.val_succ,Nat.succ_mul,add_comm],
      by rw [vecSend,f,s,List.flatMap_append,List.append_assoc]⟩

theorem scalarFields (q : WG.Raw.Q) : Fields 3 (scalar.send q) :=
  ⟨[q.p,q.n,q.d],rfl,by simp [scalar,scalarSend]⟩

theorem rowFields {r : ℕ} (M : Row r) : Fields (r*(r*3)) ((row r).send M) :=
  vectorFields (c:=vector scalar r) (fun a => vectorFields (c:=scalar) scalarFields r a) r M

theorem beforeCell {r : ℕ} (M : Row r) (p q : Fin r) :
    ∃ l : List Bits, ∃ t, l.length = p.val*(r*3)+q.val*3 ∧
      (row r).send M = l.flatMap digits ++ (scalarSend (M p q) ++ t) := by
  obtain ⟨u,a,e,h⟩ := before (c:=vector scalar r)
    (fun v => vectorFields (c:=scalar) scalarFields r v) M p
  obtain ⟨v,z,f,g⟩ := before (c:=scalar) scalarFields (M p) q
  refine ⟨u++v,z++a, by rw [List.length_append,e,f],?_⟩
  change vecSend (vector scalar r) r M = _
  change vecSend (vector scalar r) r M =
    u.flatMap digits ++ (vecSend scalar r (M p) ++ a) at h
  rw [h,g,List.flatMap_append]
  simp only [List.append_assoc]
  rfl

theorem drop_bound {r : ℕ} (l : List (Row r)) (k : ℕ) :
    (encode r (l.drop k)).length ≤ (encode r l).length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons,encode,List.length_cons,List.length_append]
      exact (ih l).trans (by omega)

end Read

theorem F.readCell {M : (i : ι) → Row (d i)} {p q : (i : ι) → Fin (d i)}
    (a : F b x (fun i => (row (d i)).send (M i) ++ t i))
    (dim : F b x (fun i => un (d i))) (r : F b x (fun i => un (p i).val))
    (c : F b x (fun i => un (q i).val)) :
    F b x (fun i => (M i (p i) (q i)).p) ∧
    F b x (fun i => (M i (p i) (q i)).n) ∧
    F b x (fun i => (M i (p i) (q i)).d) := by
  let z := fun i => M i (p i) (q i)
  let three := F.const a.src (un 3)
  have cnt := (r.mul (dim.mul three)).add (c.mul three)
  choose l s len eq using fun i => Read.beforeCell (M i) (p i) (q i)
  have h := a.skipFields cnt (t:=fun i => scalarSend (z i) ++ (s i ++ t i))
    (fun i => ⟨l i,len i,by rw [eq i];simp only [z,List.append_assoc]⟩)
  simp only [scalarSend,List.append_assoc] at h
  exact ⟨h.splitL,h.splitR.splitL,h.splitR.splitR.splitL⟩

theorem F.readNext {M : (i : ι) → Row (d i)}
    (a : F b x (fun i => (row (d i)).send (M i) ++ t i))
    (dim : F b x (fun i => un (d i))) : F b x t := by
  refine a.skipFields (dim.mul (dim.mul (F.const a.src (un 3)))) fun i => ?_
  obtain ⟨l,e,f⟩ := Read.rowFields (M i)
  exact ⟨l,e,by rw [f]⟩

variable {l : (i : ι) → List (Row (d i))}

/-- Count and skip complete matrices, freezing the cursor at the explicit end marker. -/
theorem F.walkRows (a : F b x (fun i => encode (d i) (l i)))
    (dim : F b x (fun i => un (d i))) (count : F b x (fun i => un (n i))) :
    F b x (fun i => duo (encode (d i) ((l i).drop (n i))) (un (min (n i) (l i).length))) := by
  let V := fun i k => duo (encode (d i) ((l i).drop k)) (un (min k (l i).length))
  have raw : Fits (subB b n) (fun j => encode (d j.val.1) ((l j.val.1).drop j.val.2)) :=
    Small.mono (a.dst.sub (fun j : Ix n => j.val.1)) (fun _ => Read.drop_bound ..)
  have ct : Small (subB b n) (fun j => min j.val.2 (l j.val.1).length) :=
    Small.mono (count.dst.number.sub (fun j : Ix n => j.val.1))
      (fun j => (min_le_left _ _).trans j.property.le)
  refine count.scan (s:=V) ?_ (raw.duo ct.unary) ?_
  · simpa only [V,List.drop_zero,Nat.zero_min] using a.pair (F.const a.src (un 0))
  intro κ j k u _ env idx v
  have more : F (fun i => b (j i)) u (fun i => [decide (k i < (l (j i)).length)]) := by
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
    have plus := (idx.add (F.const idx.src (un 1))).sub (fun i : S => i.val)
    apply (next.pair plus).congr
    intro i
    unfold V
    rw [min_eq_left (show k i.val+1 ≤ (l (j i.val)).length from h i)]
  · apply (v.sub Subtype.val).congr
    intro i
    have le := Nat.le_of_not_lt (of_decide_eq_false i.property)
    simp [V,List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le (le.trans (Nat.le_succ _)),
      min_eq_right le,min_eq_right (le.trans (Nat.le_succ _))]

theorem F.numRows (a : F b x (fun i => encode (d i) (l i)))
    (dim : F b x (fun i => un (d i))) : F b x (fun i => un (l i).length) :=
  (a.walkRows dim a.length).snd.congr fun _ => congrArg un (min_eq_right (len_le _ _))

theorem F.matrixFields {s : ι → ℕ} {M : (i : ι) → Fin (s i) → Row (d i)}
    {j : (i : ι) → Fin (s i)} {p q : (i : ι) → Fin (d i)}
    (a : F b x (fun i => encode (d i) (List.ofFn (M i)))) (dim : F b x (fun i => un (d i)))
    (idx : F b x (fun i => un (j i).val)) (r : F b x (fun i => un (p i).val))
    (c : F b x (fun i => un (q i).val)) :
    F b x (fun i => (M i (j i) (p i) (q i)).p) ∧
    F b x (fun i => (M i (j i) (p i) (q i)).n) ∧
    F b x (fun i => (M i (j i) (p i) (q i)).d) := by
  let t := fun i => encode (d i) ((List.ofFn (M i)).drop ((j i).val+1))
  have v := (a.walkRows dim idx).fst.congr
    (z:=fun i => true :: ((row (d i)).send (M i (j i)) ++ t i)) (fun i => by
      rw [List.drop_eq_getElem_cons (show (j i).val < (List.ofFn (M i)).length by simp)]
      simp [encode,t])
  exact v.tail.readCell (p:=p) (q:=q) (M:=fun i => M i (j i)) dim r c

#print axioms F.walkRows
#print axioms F.numRows
#print axioms F.matrixFields
#print axioms F.skipFields
#print axioms F.readCell
#print axioms F.readNext
end FastLaw.TM
