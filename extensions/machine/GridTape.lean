import Collection
import ZCode

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input

def gridCode {k : ℕ} (w : ℕ) (g : Fin k → Fin k → ℤ) : Bits :=
  vec id (List.ofFn fun i => vec (zcode w) (List.ofFn (g i)))

theorem uniform_vec_length {α : Type} {s : α → Bits} {w : ℕ} (h : ∀ x, (s x).length = w)
    (l : List α) : (vec s l).length = l.length*(2*w+2) := by
  induction l with
  | nil => simp [vec]
  | cons a l ih =>
    simp only [vec,List.flatMap_cons,List.length_cons,List.length_append,digits_len,
      h,Nat.succ_mul] at *
    omega

theorem grid_length {k : ℕ} (w : ℕ) (g : Fin k → Fin k → ℤ) :
    (gridCode w g).length = k*(2*(k*(2*w+4))+2) := by
  let row := fun i => vec (zcode w) (List.ofFn (g i))
  have len (i : Fin k) : (row i).length = k*(2*w+4) := by
    unfold row
    rw [uniform_vec_length (zcode_length w),List.length_ofFn]
    ring
  have eq : gridCode w g = vec row (List.ofFn (fun i : Fin k => i)) := by
    change vec id (List.ofFn row) = _
    rw [show (List.ofFn row) = (List.ofFn (fun i : Fin k => i)).map row by
      rw [List.map_ofFn]; rfl]
    unfold vec
    rw [List.flatMap_map]
    rfl
  rw [eq,uniform_vec_length len,List.length_ofFn]

variable {ι : Type} {b w k : ι → ℕ} {x : ι → Bits}
  {g : (i : ι) → Fin (k i) → Fin (k i) → ℤ}

theorem Fits.grid (hw : Small b w) (hk : Small b k) (v : (i : ι) → Fin (k i) → Fin (k i) → ℤ) :
    Fits b (fun i => gridCode (w i) (v i)) := by
  have row := hk.mul (((Small.num b 2).mul hw).add (Small.num b 4))
  exact (hk.mul (((Small.num b 2).mul row).add (Small.num b 2))).mono fun i =>
    (grid_length _ _).le

theorem F.gridLength (cv : F b x (fun i => gridCode (w i) (g i))) :
    F b x (fun i => un (k i)) := by
  unfold gridCode at cv
  exact cv.vecLength.congr fun i => congrArg un List.length_ofFn

theorem F.gridGet {p q : (i : ι) → Fin (k i)}
    (cv : F b x (fun i => gridCode (w i) (g i)))
    (hp : F b x (fun i => un (p i).val)) (hq : F b x (fun i => un (q i).val)) :
    F b x (fun i => zcode (w i) (g i (p i) (q i))) := by
  have r : F b x (fun i => vec (zcode (w i)) (List.ofFn (g i (p i)))) := by
    unfold gridCode at cv
    exact cv.getFn (j:=p) hp
  exact r.getFn (j:=q) hq

/-- Construct rows, then the complete grid, with one program for all
cells. In both loops the encoded prefix bound follows from the output
bound of the cell program on all indexed calls. -/
theorem F.gridBuild (size : F b x (fun i => un (k i)))
    (cell : ∀ {κ : Type} (j : κ → ι) (p q : (a : κ) → Fin (k (j a))) {u : κ → Bits},
      F (fun a => b (j a)) u (fun a => x (j a)) →
      F (fun a => b (j a)) u (fun a => un (p a).val) →
      F (fun a => b (j a)) u (fun a => un (q a).val) →
      F (fun a => b (j a)) u (fun a => zcode (w (j a)) (g (j a) (p a) (q a)))) :
    F b x (fun i => gridCode (w i) (g i)) := by
  let S := Σ i, Fin (k i)
  let row := fun a : S => a.1
  have rsz := (size.dst.number.sub row).mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)
  have r := F.refl ((size.src.sub row).duo rsz.unary)
  have dim := size.weaken row r.fst
  let T := Σ a : S, Fin (k (row a))
  let col := fun a : T => a.1
  have csz := (dim.dst.number.sub col).mono (s:=fun a => a.2.val) (fun a => a.2.isLt.le)
  have c := F.refl ((dim.src.sub col).duo csz.unary)
  have val := cell (fun a : T => a.1.1) (fun a => a.1.2) (fun a => a.2)
    c.fst.fst c.fst.snd c.snd
  have vr := dim.ofFn (s:=fun a : S => zcode (w a.1)) (f:=fun a : S => g a.1 a.2) val
  exact size.ofFn (s:=fun _ => id)
    (f:=fun i r => vec (zcode (w i)) (List.ofFn (g i r))) vr

#print axioms uniform_vec_length
#print axioms grid_length
#print axioms Fits.grid
#print axioms F.gridLength
#print axioms F.gridGet
#print axioms F.gridBuild
end FastLaw.TM
