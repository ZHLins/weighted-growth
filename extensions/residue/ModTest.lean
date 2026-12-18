import ReachMatrix
import ResidueLaw
import Snapshot
import AllInputs

namespace FastLaw.Residue
open Hom TM

theorem nonzero {m : ℕ} (h : 2 ≤ m) : NeZero m := ⟨by omega⟩

def At (i : Case) (m : ℕ) [NeZero m] : Prop :=
    ∃ X Y : Mat (ZMod m) i.d,
      walk i m X (walkLimit i) = .ret true [] ∧
      walk i m Y (walkLimit i) = .ret true [] ∧ compact_bad i m X Y

def Hit (i : Case) : Prop :=
  ∃ m : ℕ, ∃ h : 2 ≤ m, m ≤ limit i ∧ @At i m (nonzero h)

theorem hit_sound (i : Case) (h : Hit i) : Hom.answer i.A = false := by
  obtain ⟨m,h,hm,X,Y,rx,ry,failed⟩ := h
  let _ := nonzero h
  obtain ⟨u,nu,hu,rfl⟩ := (walk_iff i hm X).mp rx
  obtain ⟨v,nv,hv,rfl⟩ := (walk_iff i hm Y).mp ry
  have neq := sound i u v m ((compact_bad_iff i m _ _).mp failed)
  apply Bool.eq_false_iff.mpr
  intro ok
  have holds := (answer_equiv i.A i.hd).mp ok
  let p := fun t : Bool => if t then (v.map i.A).prod else (u.map i.A).prod
  have mem : ∀ t, p t ∈ Subsemigroup.closure (Set.range i.A) := by
    intro t
    cases t with
    | false => exact shortMem i.A _ ⟨u,nu,hu,rfl⟩
    | true => exact shortMem i.A _ ⟨v,nv,hv,rfl⟩
  have eq := (integerPairTest_iff i.A i.hd (canonical_bits i.A).2 u v).mpr (holds p mem)
  exact Bool.false_ne_true (neq.symm.trans eq)

theorem hit_complete (i : Case) (h : Hom.answer i.A = false) : Hit i := by
  by_contra missing
  apply Bool.false_ne_true
  rw [← h]
  rw [Hom.answer,checkBasis,List.all_eq_true]
  intro X hx
  rw [List.all_eq_true]
  intro Y hy
  have words := (representatives i.A).2.2
  obtain ⟨u,v,nu,nv,hu,hv,_,_,equiv,_⟩ := basis_integer_test i.A i.hd
    (canonical_bits i.A).2 (words _ hx) (words _ hy)
  have equal : integerPairTest i.A u v = true := by
    by_contra e
    obtain ⟨m,lo,hi,neq⟩ := (pair_iff i u v (hu.trans (Nat.le_succ _))
      (hv.trans (Nat.le_succ _))).mp (Bool.eq_false_iff.mpr e)
    let _ := nonzero lo
    have length := N_tight i.d i.hd
    apply missing
    exact ⟨m,lo,hi,_,_,(walk_iff i hi _).mpr ⟨u,nu,hu.trans length,rfl⟩,
      (walk_iff i hi _).mpr ⟨v,nv,hv.trans length,rfl⟩,
      (compact_bad_iff i m _ _).mpr neq⟩
  apply WG.Power.entriesEqual_iff _ _ |>.mpr
  exact (FastLaw.realize (fun b => if b then Y else X)).mp (equiv.mp equal)

theorem hit_iff (i : Case) : Hit i ↔ WG.Public.Free i.A :=
  (Iff.intro (hit_sound i) (hit_complete i)).trans (homogeneous i.A i.hd i.ha).2.1

theorem no_hit (i : Case) : ¬Hit i ↔ WG.Journal.Subexp i.A := by
  rw [← TM.Task.journal i]
  exact (not_congr (Iff.intro (hit_sound i) (hit_complete i))).trans (Iff.of_eq (Bool.not_eq_false _))

#print axioms hit_sound
#print axioms hit_complete
#print axioms hit_iff
#print axioms no_hit
end FastLaw.Residue
