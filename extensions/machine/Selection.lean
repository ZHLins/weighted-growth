import Enqueue

namespace FastLaw.TM.Case
open WG.Gen WG.Tape Hom
variable {ι : Type} {j : ι → Case} {x : ι → Bits}
  {S : (i : ι) → Stage (j i).d} {k : ι → ℕ}

theorem tick (input : F credit bits seeds)
    (orig : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (cur : F (fun i => (j i).credit) x (fun i => stageCode (j i).precision (S i)))
    (good : ∀ i, Good (j i).J (k i) (S i)) :
    F (fun i => (j i).credit) x
      (fun i => stageCode (j i).precision (advance (j i).J (S i))) := by
  have flag : F (fun i => (j i).credit) x (fun i => [!(S i).2.isEmpty]) := by
    apply cur.snd.nonempty.congr
    intro i
    cases (S i).2 <;> rfl
  apply flag.ite
  · let I := {i // (!(S i).2.isEmpty) = true}
    let v : I → ι := Subtype.val
    have nz (p : I) : (S (v p)).2 ≠ [] := by
      have h := p.property
      change (!(S (v p)).2.isEmpty) = true at h
      intro e
      simp [e] at h
    let V := fun p : I => (S (v p)).1
    let X := fun p : I => (S (v p)).2.head (nz p)
    let T := fun p : I => (S (v p)).2.tail
    have split (p : I) : S (v p) = (V p,X p::T p) := by
      unfold V X T
      rw [List.cons_head_tail]
    have code := (cur.sub v).congr (z:=fun p => stageCode (j (v p)).precision
      (V p,X p::T p)) (fun p => congrArg _ (split p))
    have valid (p : I) : Valid (j (v p)).J (V p,X p) := by
      have h := good (v p)
      rw [split p] at h
      exact Good.valid _ h
    apply (process input (orig.sub v) code valid).congr
    intro p
    change _ = stageCode (j (v p)).precision (advance (j (v p)).J (S (v p)))
    rw [split p]
  · apply (cur.sub (fun p : {i // (!(S i).2.isEmpty) = false} => p.val)).congr
    intro p
    have h := p.property
    have e : (S p.val).2 = [] := by simpa using h
    simp only [advance,e]

set_option maxHeartbeats 800000 in
theorem selection (input : F credit bits seeds) :
    F credit bits (fun i => vec (rcode i.precision) (basis i.J)) := by
  have z : F credit bits (fun i => stageCode i.precision (track i.J 0)) :=
    (F.const fits_bits []).pair input
  have st : F credit bits (fun i => stageCode i.precision (track i.J i.fuel)) := by
    refine F.scan (b:=credit) (x:=bits) (n:=fuel) (s:=fun i n => stageCode i.precision (track i.J n)) fuelProgram z fit_track ?_
    intro κ q n u _ orig _ cur
    simp only [track_next]
    exact tick (j:=q) (S:=fun i => track (q i).J (n i)) input orig cur (k:=n) (fun _ => track_good _ _)
  exact st.fst.congr fun i => congrArg _ (track_basis i.J)

#print axioms tick
#print axioms selection
end FastLaw.TM.Case
