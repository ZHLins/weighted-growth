import Integral
import TraceC

namespace FastLaw.TM
open Hom Module WG.Gen WG.Tape

abbrev Stage (d : ℕ) := List (Mat ℚ d) × List (Mat ℚ d)
variable {d a : ℕ} (A : Fin a → Mat ℚ d)
def advance (S : Stage d) : Stage d :=
  match S.2 with
  | [] => S
  | X::T => if reject (degree d) S.1 X then (S.1,T)
            else (X::S.1,children A X ++ T)

def track (k : ℕ) : Stage d := (advance A)^[k] ([],List.ofFn A)

theorem track_next (k : ℕ) : track A (k+1) = advance A (track A k) :=
  Function.iterate_succ_apply' _ _ _

theorem run_eq (k : ℕ) (S : Stage d) :
    ((advance A)^[k] S).1 =
      Hom.run A (degree d) (reject (degree d)) k S.1 S.2 := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rcases S with ⟨B,Q⟩
    rw [Function.iterate_succ_apply,ih]
    cases Q with
    | nil =>
      change Hom.run A (degree d) (reject (degree d)) k B [] = B
      cases k <;> rfl
    | cons X Q =>
      simp only [advance,run_cons]
      split <;> rfl

theorem track_basis : (track A ((capacity d+1)*a)).1 = basis A :=
  run_eq A _ ([],List.ofFn A)

structure Good (k : ℕ) (S : Stage d) : Prop where
  len : S.1.length ≤ finrank ℚ (pool (degree d) S.1)
  stored : ∀ Y ∈ S.1, Y ∈ short A S.1.length
  pending : ∀ Y ∈ S.2, Y ∈ short A (S.1.length+1)
  size : S.2.length ≤ (k+1)*a

theorem good_advance {S : Stage d} {k : ℕ} (g : Good A k S) :
    Good A (k+1) (advance A S) := by
  rcases S with ⟨B,Q⟩
  obtain ⟨len,stored,pending,size⟩ := g
  cases Q with
  | nil => exact ⟨len,stored,pending,Nat.zero_le _⟩
  | cons X Q =>
    change (X::Q).length ≤ _ at size
    rw [List.length_cons] at size
    simp only [advance]
    split
    · refine ⟨len,stored,fun Y hY => pending Y (List.mem_cons_of_mem _ hY),?_⟩
      change Q.length ≤ _
      rw [Nat.succ_mul]
      omega
    next h =>
      have new : lift (degree d) X ∉ pool (degree d) B :=
        fun t => h ((reject_iff _ _ _ len).mpr t)
      have hx := pending X List.mem_cons_self
      refine ⟨Nat.succ_le_of_lt (len.trans_lt (poolGrowth B X new)),?_,?_,?_⟩
      · intro Y hY
        rcases List.mem_cons.mp hY with rfl|old
        · exact hx
        exact longer A (stored _ old) (Nat.le_succ _)
      · intro Y hY
        rcases List.mem_append.mp hY with head|tail
        · exact nextShort A hx Y head
        exact longer A (pending _ (List.mem_cons_of_mem _ tail)) (Nat.le_succ _)
      · simp only [children,List.length_append,List.length_ofFn]
        rw [Nat.succ_mul]
        omega

theorem track_good (k : ℕ) : Good A k (track A k) := by
  induction k with
  | zero =>
    change Good A 0 ([],List.ofFn A)
    refine ⟨Nat.zero_le _,by simp,?_,by simp⟩
    intro Y h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨[j],by simp,by simp,by simp⟩
  | succ k ih => rw [track_next]; exact good_advance A ih

theorem Good.length {k : ℕ} {S : Stage d} (g : Good A k S) : S.1.length ≤ capacity d :=
  g.len.trans (poolSize _ _)

theorem Good.valid {k : ℕ} {B Q : List (Mat ℚ d)} {X : Mat ℚ d}
    (g : Good A k (B,X::Q)) : Valid A (B,X) := by
  have h := Good.length _ g
  have le := h.trans (cap_le d)
  exact ⟨h, (pool_independent _ _).mpr g.len, fun i =>
    longer A (g.stored _ (List.get_mem _ i)) (le.trans (Nat.le_succ _)),
    longer A (g.pending _ List.mem_cons_self) (Nat.succ_le_succ le)⟩

def stageCode (w : ℕ) (S : Stage d) : Bits :=
  duo (vec (rcode w) S.1) (vec (rcode w) S.2)

theorem fits_list {ι : Type} {b d w : ι → ℕ} {l : (i : ι) → List (Mat ℚ (d i))}
    (dw : Small b d) (ww : Small b w) (h : Small b (fun i => (l i).length)) :
    Fits b (fun i => vec (rcode (w i)) (l i)) := by
  have t := Small.num b 2
  have r := dw.mul ((t.mul (dw.mul ((t.mul ww).add (Small.num b 4)))).add t)
  refine (h.mul ((t.mul r).add t)).mono fun i => ?_
  exact (uniform_vec_length (rcode_length _) _).le

namespace Case
def fuel (i : Case) := (capacity i.d+1)*i.a
theorem small_fuel : Small credit fuel :=
  (cap.dst.number.add (Small.num _ 1)).mul small_a

theorem fit_track :
    Fits (subB credit fuel) (fun z => stageCode z.val.1.precision
      (track z.val.1.J z.val.2)) := by
  let j := fun z : Ix fuel => z.val.1
  have d0 := small_d.sub j
  have w := small_precision.sub j
  apply Fits.duo
  · apply fits_list d0 w
    exact (cap.dst.number.sub j).mono fun z => Good.length _ (track_good _ _)
  · apply fits_list d0 w
    exact (((small_fuel.add (Small.num _ 1)).mul small_a).sub j).mono fun z =>
      (track_good _ _).size.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ z.property.le))

#print axioms track_basis
#print axioms track_good
#print axioms Good.valid
#print axioms fit_track
end Case
end FastLaw.TM
