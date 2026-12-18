import WalkTimeJoint

namespace FastLaw.TM
open WG.Tape WG.Multi WG.Valid
open Slim (Lower)

variable {q : Op} {hw : 1 < width q} {z : Bits} {b : Bool} {C m : ℕ}

private theorem inject_cells {α : Type} {S : Set α} (finite : S.Finite)
    (f : Fin m → α) (inj : Function.Injective f) (inside : ∀ j, f j ∈ S) : m ≤ S.ncard := by
  have sub : Set.range f ⊆ S := by rintro _ ⟨j,rfl⟩;exact inside j
  simpa only [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
    using Set.ncard_le_ncard sub finite

private theorem crossing (x : ℕ → ℤ) (start : x 0 = 0)
    (step : ∀ t, -1 ≤ x (t+1) - x t ∧ x (t+1) - x t ≤ 1)
    (n : ℕ) (y : ℤ) (between : (0 ≤ y ∧ y ≤ x n) ∨ (x n ≤ y ∧ y ≤ 0)) :
    ∃ t, x t = y := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    by_cases e : x (n+1) = y
    · exact ⟨_,e⟩
    exact ih (by have := step n;omega)

/-- The size of the set of visited cells also bounds every displacement,
since a unit-speed head cannot skip any intervening cell. -/
theorem Motion.in_count (h : Quartic q hw z b C) :
    Motion.Safe q hw z b (Motion.used q hw z).ncard := by
  have f := h.1.cells.2.1
  refine ⟨?_,h.1.cells.1.2.1,fun j n => ?_⟩
  · exact inject_cells f (fun i => (⟨0,by omega⟩,(i.val:ℤ)))
      (fun i k e => Fin.ext (by simp only [Prod.mk.injEq] at e;omega))
      (fun i => Or.inl ⟨rfl,by omega,by omega⟩)
  let x := head (guarded q hw) (first q z) j
  have step (t : ℕ) : -1 ≤ x (t+1) - x t ∧ x (t+1) - x t ≤ 1 := by
    unfold x
    rw [head_add,head,head,add_zero]
    have := shift_unit (guarded q hw) (run (guarded q hw) t (first q z)) j
    omega
  have a : (x n).toNat ≤ (used q hw z).ncard :=
    inject_cells f (fun i => (j,(i.val:ℤ)))
      (fun i k e => Fin.ext (by simp only [Prod.mk.injEq] at e;omega))
      (fun i => Or.inr (crossing x rfl step n _ (by omega)))
  have c : (-x n).toNat ≤ (used q hw z).ncard :=
    inject_cells f (fun i => (j,-(i.val:ℤ)))
      (fun i k e => Fin.ext (by simp only [Prod.mk.injEq] at e;omega))
      (fun i => Or.inr (crossing x rfl step n _ (by omega)))
  change -((used q hw z).ncard:ℤ) ≤ x n ∧ x n ≤ _
  omega

/-- Every simulated configuration is realized as a genuine packed tape.
If the source has halted, the same simulation instant can be reused. -/
theorem ST.packed_at (q : Op) (hw : 1 < width q) (z : Bits) (n : ℕ) :
    let M := guarded q hw
    let c := WG.Multi.run M n (first q z)
    ∃ t m, 0 < m ∧ WG.Single.Small c m ∧
      ST.run M t (lift (loadRaw q z)) = lift (WG.Single.pack c m) := by
  dsimp only
  induction n with
  | zero => exact ⟨1,max 1 z.length,by omega,WG.Single.small_input q z,(boot_step q hw z).1⟩
  | succ n ih =>
    obtain ⟨t,m,pos,sz,h⟩ := ih
    let M := guarded q hw
    let c := WG.Multi.run M n (first q z)
    rw [WG.Multi.run_add,WG.Multi.run,WG.Multi.run]
    by_cases halt : c.pc.val = cap q
    · rw [stableGuard hw c halt]
      exact ⟨_,_,pos,sz,h⟩
    obtain ⟨l,_,r⟩ := fit_bounds M c m (m+1) pos (Nat.le_succ _) sz
      (WG.Single.grows M c m pos sz)
    exact ⟨t+(2*m+3),_,pos.trans_le l,r,by rw [ST.run_add,h];exact (cycle M c m halt pos sz).1⟩

/-- Even an empty encoded column occupies a physical cell of the packed
tape, because it carries a present symbol. -/
theorem ST.in_count (h : Quartic q hw z b C) (n : ℕ) :
    WG.Single.Small (WG.Multi.run (guarded q hw) n (first q z)) (2*(used q hw z).ncard+1) := by
  obtain ⟨t,m,_,sz,eq⟩ := packed_at q hw z n
  let u := head (guarded q hw) t (lift (loadRaw q z))
  have le : m ≤ (used q hw z).ncard := by
    refine inject_cells h.2.1.cells.1 (fun i => u + i.val)
      (fun i j e => Fin.ext (by simpa using e)) (fun j => ?_)
    apply (occupied q hw z t).2 j.val
    rw [eq]
    change WG.Single.rray _ m 0 j.val ≠ none
    simp [WG.Single.rray,j.isLt]
  exact fun i hi => sz i (by omega)

theorem count_lower (h : Quartic q hw z b C)
    (low : Lower q hw z (2^(fourth z/676))) (pos : 1 ≤ m)
    (sz : ∀ i, WG.Single.Small (run (guarded q hw) i (first q z)) (2*m+1)) :
    fourth z < 676*Motion.stretch q * m := by
  obtain ⟨t,lt,done,_⟩ := Motion.first_visit h.1.cells.1.2.1 sz
  have halt : (run (guarded q hw) t (first q z)).pc.val = cap q := by
    rw [done]
    exact Nat.min_self _
  have power := ((low.1 t halt).trans lt).trans_le (Motion.capacity_linear q pos)
  have e : fourth z/676 < Motion.stretch q*m := by
    by_contra! g
    exact power.not_ge (Nat.pow_le_pow_right (by decide) g)
  have u := (Nat.div_lt_iff_lt_mul (by decide : 0 < 676)).mp e
  rwa [Nat.mul_assoc,Nat.mul_comm 676]

/-- Both cardinalities count actual cells. The multiplier depends only
on the fixed program and the encoding of its configurations. -/
theorem matching_space (h : Quartic q hw z b C) (low : Lower q hw z (2^(fourth z/676))) :
    fourth z < 676*Motion.stretch q * (Motion.used q hw z).ncard ∧
    fourth z < 676*Motion.stretch q * (ST.used q hw z).ncard := by
  have a : (Motion.used q hw z).Nonempty :=
    ⟨(⟨0,by omega⟩,0),Or.inr ⟨0,rfl⟩⟩
  have d : (ST.used q hw z).Nonempty := ⟨0,Or.inr ⟨0,rfl⟩⟩
  exact ⟨count_lower h low ((Set.ncard_pos h.1.cells.2.1).mpr a) (Motion.in_count h).small,
    count_lower h low ((Set.ncard_pos h.2.1.cells.1).mpr d) (ST.in_count h)⟩

/-- The fourth power is sharp for these two machines. On the same
one-generator family, their first halts require exponential time in
this fourth power and their counts of actual cells have quartic order. -/
theorem quartic_sharp :
    ∃ (q : Op) (hw : 1 < width q) (C D : ℕ), 0 < C ∧ 0 < D ∧
    FiniteGuard q ∧ ST.Hardware q ∧
    (∀ z : Bits, ∃ b : Bool, Quartic q hw z b C ∧ (b = true ↔ Accepts z)) ∧
    ∀ d : ℕ, ∀ hd : 2 ≤ d, let z := (zeroCase d (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd)).bits
      Quartic q hw z true C ∧ Lower q hw z (2^(fourth z/676)) ∧
      fourth z < D * (Motion.used q hw z).ncard ∧
      fourth z < D * (ST.used q hw z).ncard := by
  obtain ⟨q,hw,C,pos,f,st,all,_,_,low,_⟩ := quartic_and_time
  refine ⟨q,hw,C,676*Motion.stretch q,pos,by unfold Motion.stretch;omega,
    f,st,all,fun d hd => ?_⟩
  let pos : 0 < d := by omega
  obtain ⟨b,h,e⟩ := all (zeroCase d pos).bits
  have y := e.mpr ((accepts_case _).mpr (zero_answer d pos))
  subst b
  exact ⟨h,low d hd,matching_space h (low d hd)⟩

#print axioms count_lower
#print axioms matching_space
#check quartic_sharp
#print axioms quartic_sharp
#print axioms Motion.in_count
#print axioms ST.packed_at
#print axioms ST.in_count
end FastLaw.TM
