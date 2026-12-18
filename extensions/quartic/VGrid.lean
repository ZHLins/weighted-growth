import VUnary
import VBudget

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen
variable {ι : Type} {b n : ι → ℕ} {x : ι → Bits}
  {α β : ι → Type} {s : (i : ι) → α i → Bits} {t : (i : ι) → β i → Bits}
  {l r : (i : ι) → List (α i)} {f : (i : ι) → Fin (n i) → α i}

theorem V.get {j : (i : ι) → Fin (l i).length}
    (cv : V b x (fun i => vec (s i) (l i))) (cj : V b x (fun i => un (j i).val)) :
    V b x (fun i => s i ((l i).get (j i))) := by
  let stateFn := fun i k => vec (s i) ((l i).drop k)
  have drop (i : ι) (k : ℕ) (hk : k < (l i).length) :
      stateFn i k = true :: (digits (s i ((l i).get ⟨k,hk⟩)) ++ stateFn i (k+1)) := by
    unfold stateFn
    rw [List.drop_eq_getElem_cons hk]
    rfl
  have state : V b x (fun i => stateFn i (j i).val) := by
    refine cj.scan (s := stateFn) (by simpa [stateFn] using cv) ?_ ?_
    · exact Lin.mono (cv.dst.sub (fun a : Ix (fun i => (j i).val) => a.val.1))
        fun _ => vec_drop_le ..
    intro κ q k u lt _ _ val
    have v := val.congr (z := fun i => true :: (digits (s (q i)
      ((l (q i)).get ⟨k i,(lt i).trans (j (q i)).isLt⟩)) ++ stateFn (q i) (k i+1)))
      fun i => drop _ _ _
    exact v.tail.splitR
  have out := state.congr (z := fun i => true ::
    (digits (s i ((l i).get (j i))) ++ stateFn i ((j i).val+1))) fun i => drop _ _ (j i).isLt
  exact out.tail.splitL

theorem V.getFn {j : (i : ι) → Fin (n i)}
    (cv : V b x (fun i => vec (s i) (List.ofFn (f i))))
    (cj : V b x (fun i => un (j i).val)) : V b x (fun i => s i (f i (j i))) := by
  let idx := fun i => (⟨(j i).val,by simp⟩ : Fin (List.ofFn (f i)).length)
  exact (cv.get (j:=idx) cj).congr (fun i => by simp [idx])

theorem V.ofFn (cn : V b x (fun i => un (n i)))
    (all : Sized b (fun i => vec (s i) (List.ofFn (f i))))
    (h : V (fun a : Σ i, Fin (n i) => b a.1)
      (fun a => duo (x a.1) (un a.2.val)) (fun a => s a.1 (f a.1 a.2))) :
    V b x (fun i => vec (s i) (List.ofFn (f i))) := by
  let stateFn := fun i k => vec (s i) ((List.ofFn (f i)).take k)
  have state : V b x (fun i => stateFn i (n i)) := by
    refine cn.scan (s:=stateFn) (by simpa [stateFn,vec] using V.const cn.src []) ?_ ?_
    · exact Lin.mono (all.sub (fun a : Ix n => a.val.1)) fun _ => vec_take_le ..
    intro κ q j u lt inp idx val
    let g := fun i => (⟨q i,j i,lt i⟩ : Σ i, Fin (n i))
    have a := (inp.pair idx).trans (h.sub g)
    apply (val.append ((V.const val.src [true]).append a.wrap)).congr
    intro i
    have hj : j i < (List.ofFn (f (q i))).length := by simpa using lt i
    simp [stateFn,vec,List.take_add_one,List.getElem?_eq_getElem hj,g]
  exact state.congr fun i => by simp [stateFn,List.take_of_length_le]

theorem V.vecLength (cv : V b x (fun i => vec (s i) (l i))) :
    V b x (fun i => un (l i).length) := by
  let N := fun i => (vec (s i) (l i)).length
  let stateFn := fun i k => duo (vec (s i) ((l i).drop k)) (un (min k (l i).length))
  have lower (i : ι) : (l i).length ≤ N i := vec_length_lower _ _
  have state : V b x (fun i => stateFn i (N i)) := by
    have sub := cv.dst.sub (fun a : Ix N => a.val.1)
    have sz : Sized (subB b N) (fun a => vec (s a.val.1) ((l a.val.1).drop a.val.2)) :=
      Lin.mono sub (fun _ => vec_drop_le ..)
    have ct : Lin (subB b N) (fun a => min a.val.2 (l a.val.1).length) :=
      Lin.mono sub fun a => (min_le_left _ _).trans a.property.le
    refine cv.length.scan (s:=stateFn) ?_ (sz.duo ct.unary) ?_
    · simpa [stateFn] using cv.pair (V.const cv.src (un 0))
    intro κ q j u _ _ idx v
    have flag : V (fun i => b (q i)) u (fun i => [decide (j i < (l (q i)).length)]) := by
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
      have plus := (idx.add (V.const idx.src (un 1))).sub (fun i : S => i.val)
      apply (split.tail.splitR.pair plus).congr
      intro i
      unfold stateFn
      rw [show min (j i.val+1) (l (q i.val)).length = j i.val+1 from min_eq_left (lt i)]
    · apply (v.sub Subtype.val).congr
      intro i
      have le := Nat.le_of_not_lt (of_decide_eq_false i.property)
      simp [stateFn,List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le (le.trans (Nat.le_succ _)),
        min_eq_right le,min_eq_right (le.trans (Nat.le_succ _))]
  exact state.snd.congr fun i => congrArg un (min_eq_right (lower i))

end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input

variable {ι : Type} {b w k : ι → ℕ} {x : ι → Bits}
  {g : (i : ι) → Fin (k i) → Fin (k i) → ℤ}

theorem V.gridLength (cv : V b x (fun i => gridCode (w i) (g i))) :
    V b x (fun i => un (k i)) := by
  unfold gridCode at cv
  exact cv.vecLength.congr fun i => congrArg un List.length_ofFn

theorem V.gridGet {p q : (i : ι) → Fin (k i)}
    (cv : V b x (fun i => gridCode (w i) (g i)))
    (hp : V b x (fun i => un (p i).val)) (hq : V b x (fun i => un (q i).val)) :
    V b x (fun i => zcode (w i) (g i (p i) (q i))) := by
  have r : V b x (fun i => vec (zcode (w i)) (List.ofFn (g i (p i)))) := by
    unfold gridCode at cv
    exact cv.getFn (j:=p) hp
  exact r.getFn (j:=q) hq

theorem V.gridBuild (size : V b x (fun i => un (k i)))
    (room : GridRoom b k w)
    (cell : ∀ {κ : Type} (j : κ → ι) (p q : (a : κ) → Fin (k (j a))) {u : κ → Bits},
      V (fun a => b (j a)) u (fun a => x (j a)) →
      V (fun a => b (j a)) u (fun a => un (p a).val) →
      V (fun a => b (j a)) u (fun a => un (q a).val) →
      V (fun a => b (j a)) u (fun a => zcode (w (j a)) (g (j a) (p a) (q a)))) :
    V b x (fun i => gridCode (w i) (g i)) := by
  let S := Σ i, Fin (k i)
  let row := fun a : S => a.1
  have rsz := (size.dst.number.sub row).mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)
  have r := V.refl ((size.src.sub row).duo rsz.unary)
  have dim := size.weaken row r.fst
  let T := Σ a : S, Fin (k (row a))
  let col := fun a : T => a.1
  have csz := (dim.dst.number.sub col).mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)
  have c := V.refl ((dim.src.sub col).duo csz.unary)
  have val := cell (fun a : T => a.1.1) (fun a => a.1.2) (fun a => a.2)
    c.fst.fst c.fst.snd c.snd
  have rowFits : Sized (fun a : S => b a.1) (fun a => vec (zcode (w a.1)) (List.ofFn (g a.1 a.2))) := by
    refine Lin.mono (room.sub row) fun a => ?_
    rw [uniform_vec_length (zcode_length _),List.length_ofFn]
    have l : 0 < k a.1 := Nat.zero_lt_of_lt a.2.isLt
    have h := Nat.le_mul_of_pos_left (2*(k a.1*(2*w a.1+4))+2) l
    dsimp [row]
    nlinarith
  have vr := dim.ofFn (s:=fun a : S => zcode (w a.1)) (f:=fun a : S => g a.1 a.2) rowFits val
  exact size.ofFn (s:=fun _ => id)
    (f:=fun i r => vec (zcode (w i)) (List.ofFn (g i r))) (room.grid g) vr

#print axioms V.get
#print axioms V.ofFn
#print axioms V.gridBuild
end FastLaw.TM
