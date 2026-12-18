import Length
import Unary

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen
variable {ι : Type} {b n : ι → ℕ} {x : ι → Bits}
  {α β : ι → Type} {s : (i : ι) → α i → Bits} {t : (i : ι) → β i → Bits}
  {l r : (i : ι) → List (α i)} {f : (i : ι) → Fin (n i) → α i}

section Size
variable {A : Type} (e : A → Bits) (w : List A)

theorem vec_length_lower : w.length ≤ (vec e w).length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [vec,List.flatMap_cons,List.length_cons,List.length_append] at *
    omega

theorem vec_length_upper (u : ℕ) (h : ∀ a ∈ w, (e a).length ≤ u) :
    (vec e w).length ≤ w.length * (2*u+2) := by
  induction w with
  | nil => simp [vec]
  | cons a w ih =>
    have bound := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have atom := h a List.mem_cons_self
    simp only [vec,List.flatMap_cons,List.length_cons,List.length_append,digits_len,
      Nat.succ_mul] at *
    omega

theorem vec_take_le (k : ℕ) :
    (vec e (w.take k)).length ≤ (vec e w).length := by
  have eq : vec e w = vec e (w.take k) ++ vec e (w.drop k) := by
    rw [vec,vec,vec,← List.flatMap_append,List.take_append_drop]
  exact eq.symm ▸ (List.length_append ..).symm ▸ Nat.le_add_right _ _

theorem vec_drop_le (k : ℕ) :
    (vec e (w.drop k)).length ≤ (vec e w).length := by
  have eq : (vec e (w.take k)).length + (vec e (w.drop k)).length = (vec e w).length := by
    rw [← List.length_append,vec,vec,vec,← List.flatMap_append,List.take_append_drop]
  exact (Nat.le_add_left _ _).trans_eq eq
end Size

theorem F.vecCons {y : (i : ι) → α i}
    (a : F b x (fun i => s i (y i))) (c : F b x (fun i => vec (s i) (l i))) :
    F b x (fun i => vec (s i) (y i :: l i)) :=
  ((F.const a.src [true]).append a.wrap).append c

theorem F.vecAppend (a : F b x (fun i => vec (s i) (l i)))
    (c : F b x (fun i => vec (s i) (r i))) :
    F b x (fun i => vec (s i) (l i ++ r i)) :=
  (a.append c).congr (fun i => by simp [vec])

theorem F.get {j : (i : ι) → Fin (l i).length}
    (cv : F b x (fun i => vec (s i) (l i))) (cj : F b x (fun i => un (j i).val)) :
    F b x (fun i => s i ((l i).get (j i))) := by
  let V := fun i k => vec (s i) ((l i).drop k)
  have drop (i : ι) (k : ℕ) (hk : k < (l i).length) :
      V i k = true :: (digits (s i ((l i).get ⟨k,hk⟩)) ++ V i (k+1)) := by
    unfold V
    rw [List.drop_eq_getElem_cons hk]
    rfl
  have state : F b x (fun i => V i (j i).val) := by
    refine cj.scan (s := V) (by simpa [V] using cv) ?_ ?_
    · exact Small.mono (cv.dst.sub (fun a : Ix (fun i => (j i).val) => a.val.1))
        fun _ => vec_drop_le ..
    intro κ q k u lt _ _ val
    have v := val.congr (z := fun i => true :: (digits (s (q i)
      ((l (q i)).get ⟨k i,(lt i).trans (j (q i)).isLt⟩)) ++ V (q i) (k i+1)))
      fun i => drop _ _ _
    exact v.tail.splitR
  have out := state.congr (z := fun i => true ::
    (digits (s i ((l i).get (j i))) ++ V i ((j i).val+1))) fun i => drop _ _ (j i).isLt
  exact out.tail.splitL

theorem F.getFn {j : (i : ι) → Fin (n i)}
    (cv : F b x (fun i => vec (s i) (List.ofFn (f i))))
    (cj : F b x (fun i => un (j i).val)) : F b x (fun i => s i (f i (j i))) := by
  let idx := fun i => (⟨(j i).val,by simp⟩ : Fin (List.ofFn (f i)).length)
  exact (cv.get (j:=idx) cj).congr (fun i => by simp [idx])

theorem Fits.ofFn (cn : Small b n)
    (h : Fits (fun a : Σ i, Fin (n i) => b a.1) (fun a => s a.1 (f a.1 a.2))) :
    Fits b (fun i => vec (s i) (List.ofFn (f i))) := by
  obtain ⟨k,hk⟩ := h
  have e : Small b (fun i => (b i+2)^k) := ⟨k,fun _ => le_rfl⟩
  refine (cn.mul (((Small.num b 2).mul e).add (Small.num b 2))).mono fun i => ?_
  have bd := vec_length_upper (s i) (List.ofFn (f i)) ((b i+2)^k) (by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hk ⟨i,j⟩)
  rwa [List.length_ofFn] at bd

theorem F.ofFn (cn : F b x (fun i => un (n i)))
    (h : F (fun a : Σ i, Fin (n i) => b a.1)
      (fun a => duo (x a.1) (un a.2.val)) (fun a => s a.1 (f a.1 a.2))) :
    F b x (fun i => vec (s i) (List.ofFn (f i))) := by
  let V := fun i k => vec (s i) ((List.ofFn (f i)).take k)
  have all := Fits.ofFn (f:=f) (s:=s) cn.dst.number h.dst
  have state : F b x (fun i => V i (n i)) := by
    refine cn.scan (s:=V) (by simpa [V,vec] using F.const cn.src []) ?_ ?_
    · exact Small.mono (all.sub (fun a : Ix n => a.val.1)) fun _ => vec_take_le ..
    intro κ q j u lt inp idx val
    let g := fun i => (⟨q i,j i,lt i⟩ : Σ i, Fin (n i))
    have a := (inp.pair idx).trans (h.sub g)
    apply (val.append ((F.const val.src [true]).append a.wrap)).congr
    intro i
    have hj : j i < (List.ofFn (f (q i))).length := by simpa using lt i
    simp [V,vec,List.take_add_one,List.getElem?_eq_getElem hj,g]
  exact state.congr fun i => by simp [V,List.take_of_length_le]

theorem F.range (cn : F b x (fun i => un (n i))) :
    F b x (fun i => vec un (List.range (n i))) := by
  have size := cn.dst.number.sub (fun a : Σ i, Fin (n i) => a.1)
  have ix := (size.mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)).unary
  have env := F.refl ((cn.src.sub (fun a : Σ i, Fin (n i) => a.1)).duo ix)
  apply (cn.ofFn (s:=fun _ => un) (f:=fun _ => Fin.val) env.snd).congr
  intro i
  congr 1
  exact List.ext_getElem (by simp) (by intros; simp)

/-- Use the encoded length as a clock and stop changing the state once
all list elements have been removed. Both fields are bounded by the
original bit length. -/
theorem F.vecLength (cv : F b x (fun i => vec (s i) (l i))) :
    F b x (fun i => un (l i).length) := by
  let N := fun i => (vec (s i) (l i)).length
  let V := fun i k => duo (vec (s i) ((l i).drop k)) (un (min k (l i).length))
  have lower (i : ι) : (l i).length ≤ N i := vec_length_lower _ _
  have state : F b x (fun i => V i (N i)) := by
    have sub := cv.dst.sub (fun a : Ix N => a.val.1)
    have sz : Fits (subB b N) (fun a => vec (s a.val.1) ((l a.val.1).drop a.val.2)) :=
      Small.mono sub (fun _ => vec_drop_le ..)
    have ct : Small (subB b N) (fun a => min a.val.2 (l a.val.1).length) :=
      Small.mono sub fun a => (min_le_left _ _).trans a.property.le
    refine cv.length.scan (s:=V) ?_ (sz.duo ct.unary) ?_
    · simpa [V] using cv.pair (F.const cv.src (un 0))
    intro κ q j u _ _ idx v
    have flag : F (fun i => b (q i)) u (fun i => [decide (j i < (l (q i)).length)]) := by
      apply v.fst.nonempty.congr
      intro i
      by_cases e : j i < (l (q i)).length
      · rw [List.drop_eq_getElem_cons e,decide_eq_true e]
        rfl
      · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt e)]
        simp [vec,e]
    apply flag.ite
    · let S := {i // decide (j i < (l (q i)).length) = true}
      have lt (i : S) : j i.val < (l (q i.val)).length := of_decide_eq_true i.property
      let head := fun i : S => s (q i.val) ((l (q i.val)).get ⟨j i.val,lt i⟩)
      let tail := fun i : S => vec (s (q i.val)) ((l (q i.val)).drop (j i.val+1))
      have split := (v.fst.sub (fun i : S => i.val)).congr
        (z:=fun i => true :: (digits (head i) ++ tail i)) (fun i => by
          rw [List.drop_eq_getElem_cons (lt i)]
          rfl)
      have plus := (idx.add (F.const idx.src (un 1))).sub (fun i : S => i.val)
      apply (split.tail.splitR.pair plus).congr
      intro i
      unfold V
      rw [show min (j i.val+1) (l (q i.val)).length = j i.val+1 from min_eq_left (lt i)]
    · apply (v.sub Subtype.val).congr
      intro i
      have le := Nat.le_of_not_lt (of_decide_eq_false i.property)
      simp [V,List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le (le.trans (Nat.le_succ _)),
        min_eq_right le,min_eq_right (le.trans (Nat.le_succ _))]
  exact state.snd.congr fun i => congrArg un (min_eq_right (lower i))

/-- Only actual list positions occur in the common map program.
The output size follows from the uniform bound of this program. -/
theorem F.map {g : (i : ι) → α i → β i}
    (cv : F b x (fun i => vec (s i) (l i)))
    (h : F (fun a : Σ i, Fin (l i).length => b a.1)
      (fun a => duo (x a.1) (s a.1 ((l a.1).get a.2)))
      (fun a => t a.1 (g a.1 ((l a.1).get a.2)))) :
    F b x (fun i => vec (t i) ((l i).map (g i))) := by
  let ix := fun a : Σ i, Fin (l i).length => a.1
  have cn := cv.vecLength
  have sz := (cn.dst.number.sub ix).mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)
  have env := F.refl ((cv.src.sub ix).duo sz.unary)
  have val := (cv.weaken ix env.fst).get (j:=fun a => a.2) env.snd
  have seq := cn.ofFn (f:=fun i => g i ∘ (l i).get) (s:=t) ((env.fst.pair val).trans h)
  exact seq.congr fun i => by rw [← List.map_ofFn,List.ofFn_get]

/-- A single bounded step program for every valid position. The explicit
size hypothesis concerns the accumulator at the beginning of each step. -/
theorem F.fold {z : ι → ℕ → Bits}
    (cv : F b x (fun i => vec (s i) (l i))) (cz : F b x (fun i => z i 0))
    (size : Fits (fun a : Σ i, Fin (l i).length => b a.1) (fun a => z a.1 a.2.val))
    (h : F (fun a : Σ i, Fin (l i).length => b a.1)
      (fun a => duo (x a.1) (duo (s a.1 ((l a.1).get a.2)) (z a.1 a.2.val)))
      (fun a => z a.1 (a.2.val+1))) : F b x (fun i => z i (l i).length) := by
  let ix := fun a : Ix (fun i => (l i).length) =>
    (⟨a.val.1,a.val.2,a.property⟩ : Σ i, Fin (l i).length)
  refine cv.vecLength.scan (s:=z) cz (size.sub ix) ?_
  intro κ q k u lt inp idx v
  let pos := fun i => (⟨k i,lt i⟩ : Fin (l (q i)).length)
  have val := (cv.weaken q inp).get (j:=pos) idx
  exact (inp.pair (val.pair v)).trans (h.sub fun i => ⟨q i,pos i⟩)

/-- Ordinary left fold with a list-valued accumulator. Both the input and
the output use the delimited vector representation. -/
theorem F.foldVec {g : (i : ι) → List (β i) → α i → List (β i)}
    {z : (i : ι) → List (β i)}
    (cv : F b x (fun i => vec (s i) (l i))) (cz : F b x (fun i => vec (t i) (z i)))
    (size : Fits (fun a : Σ i, Fin (l i).length => b a.1)
      (fun a => vec (t a.1) (((l a.1).take a.2.val).foldl (g a.1) (z a.1))))
    (h : F (fun a : Σ i, Fin (l i).length => b a.1)
      (fun a => duo (x a.1) (duo (s a.1 ((l a.1).get a.2))
        (vec (t a.1) (((l a.1).take a.2.val).foldl (g a.1) (z a.1)))))
      (fun a => vec (t a.1) (g a.1 (((l a.1).take a.2.val).foldl (g a.1) (z a.1))
        ((l a.1).get a.2)))) :
    F b x (fun i => vec (t i) ((l i).foldl (g i) (z i))) := by
  let v := fun i k => vec (t i) (((l i).take k).foldl (g i) (z i))
  have u : F b x (fun i => v i (l i).length) := by
    refine cv.fold (z:=v) (by simpa [v] using cz) size (h.congr ?_)
    intro a
    unfold v
    rw [List.take_add_one,List.getElem?_eq_getElem a.2.isLt,List.foldl_append]
    rfl
  exact u.congr fun i => by simp [v]

#print axioms vec_length_lower
#print axioms vec_length_upper
#print axioms vec_take_le
#print axioms vec_drop_le
#print axioms F.vecLength
#print axioms F.map
#print axioms F.fold
#print axioms F.foldVec
#print axioms F.vecCons
#print axioms F.vecAppend
#print axioms F.get
#print axioms F.getFn
#print axioms Fits.ofFn
#print axioms F.ofFn
#print axioms F.range
end FastLaw.TM
