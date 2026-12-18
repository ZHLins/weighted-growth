import SearchProblem

namespace FastLaw.TM.Search
open WG.Tape FastLaw.Residue Hom

theorem triplet (i : Case) (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ limit i)
    (X Y : Mat (ZMod q) i.d) :
    ∃ v : Bits, v.length = count i ∧ chosen i v = q ∧
      first i q v = X ∧ second i q v = Y := by
  obtain ⟨s,hs,eq⟩ := i.mod_onto q lo hi
  obtain ⟨a,ha,hx⟩ := draw_onto i.d q i.roomBits lo (i.width_ok _ hi) X
  obtain ⟨b,hb,hy⟩ := draw_onto i.d q i.roomBits lo (i.width_ok _ hi) Y
  change a.length = packet i at ha
  change b.length = packet i at hb
  refine ⟨s++(a++b),by simp only [List.length_append,hs,ha,hb,count],?_,?_,?_⟩
  · rwa [chosen,bitsQ,←hs,List.take_left]
  · rwa [first,←hs,List.drop_left,←ha,List.take_left]
  rwa [second,←hs,List.drop_left,←ha,List.drop_left]

def good (i : Case) (m : ℕ) [NeZero m] (X Y : Mat (ZMod m) i.d) :=
  compact_bad i m X Y ∧ reach (gen i m) (6*i.d^3) X = true ∧
    reach (gen i m) (6*i.d^3) Y = true

theorem at_good (i : Case) (m : ℕ) [NeZero m] (h : m ≤ limit i) :
    At i m ↔ ∃ X Y, good i m X Y := by
  simp only [At,walk_cutoff i h,State.ret.injEq,and_true,good]
  exact exists_congr fun _ => exists_congr fun _ => by tauto

theorem found (i : Case) (v : Bits) :
    check (.inl i) v = true ↔
    @good i (chosen i v) (nonzero (i.mod_lower _))
      (first i (chosen i v) v) (second i (chosen i v) v) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,test,decide_eq_true_iff]
  rfl

theorem top_iff (i : Case) :
    accept (.inl i) = true ↔ ∃ v : Bits, v.length = count i ∧ check (.inl i) v = true := by
  rw [accept,Bool.not_eq_true']
  constructor
  · intro no
    obtain ⟨m,lo,hi,h⟩ := hit_complete i no
    let _ := nonzero lo
    obtain ⟨X,Y,g⟩ := (at_good i m hi).mp h
    obtain ⟨v,len,eq,hx,hy⟩ := triplet i m lo hi X Y
    refine ⟨v,len,(found i v).mpr ?_⟩
    subst m
    rw [hx,hy]
    exact g
  rintro ⟨v,_,e⟩
  have lo : 2 ≤ chosen i v := i.mod_lower _
  have hi : chosen i v ≤ limit i := i.mod_upper _
  let _ := nonzero lo
  exact hit_sound i ⟨_,lo,hi,(at_good i _ hi).mpr ⟨_,_,(found i v).mp e⟩⟩

theorem via {q : ℕ} [NeZero q] (i : Case) {m : ℕ} (pos : m ≠ 0)
    (X : Mat (ZMod q) i.d) :
    reach (gen i q) m X = true ↔
      ∃ U V, (U = X ∨ U*V = X) ∧ reach (gen i q) (m-1) U = true ∧
        reach (gen i q) (m-1) V = true := by
  cases m with
  | zero => contradiction
  | succ k =>
    rw [reach_succ,Nat.succ_sub_one]
    constructor
    · rintro (h|⟨u,v,e,a,b⟩)
      · exact ⟨X,X,Or.inl rfl,h,h⟩
      exact ⟨u,v,Or.inr e,a,b⟩
    rintro ⟨u,v,e,a,b⟩
    rcases e with rfl|eq
    · exact Or.inl a
    exact Or.inr ⟨_,_,eq,a,b⟩

theorem request_iff (r : Goal) :
    accept (.inr r) = true ↔ ∃ v : Bits, v.length = count r.data ∧ check (.inr r) v = true := by
  by_cases z : r.k = 0
  · simp only [check,z,ite_true]
    exact ⟨fun h => ⟨List.replicate _ false,List.length_replicate,h⟩,fun ⟨_,_,e⟩ => e⟩
  let _ := nonzero r.lo
  rw [accept,via r.data z]
  simp only [check,ite_eq_right z,factor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨U,V,e,a,b⟩
    obtain ⟨v,len,_,hu,hv⟩ := triplet r.data r.q r.lo r.hi U V
    refine ⟨v,len,?_⟩
    rw [hu,hv]
    exact ⟨e,a,b⟩
  rintro ⟨v,_,e,a,b⟩
  exact ⟨_,_,e,a,b⟩

theorem correct : game.Spec := by
  refine ⟨?_,fun j v _ => leaves j v⟩
  rintro (i|r)
  · exact top_iff i
  exact request_iff r

#print axioms triplet
#print axioms at_good
#print axioms found
#print axioms top_iff
#print axioms via
#print axioms request_iff
#print axioms correct
end FastLaw.TM.Search
