import HWBlank

namespace FastLaw.TM.Motion
open WG.Tape WG.Input WG.Multi WG.Valid

variable {N k m L : ℕ}

/-- A control label and the two rays of each track relative to its head.
The head position is not itself inspected by the transition table. A
collision in these coordinates gives identical future configurations. -/
def columns (m : ℕ) (c : Config N k) : Fin (N+1) × (Fin m → WG.Single.Cell k) :=
  (c.pc, fun i => WG.Single.col c i.val)

theorem recover {c d : Config N k} (s : WG.Single.Small c m) (t : WG.Single.Small d m)
    (eq : columns m c = columns m d) : c = d := by
  have pc : c.pc = d.pc := congrArg Prod.fst eq
  have data : ∀ i, WG.Single.col c i = WG.Single.col d i := by
    intro i
    by_cases h : i < m
    · exact congrFun (congrArg Prod.snd eq) ⟨i,h⟩
    rw [s _ (by omega), t _ (by omega)]
  have tapes : c.tapes = d.tapes := by
    funext j
    have l : (c.tapes j).left = (d.tapes j).left := funext fun i =>
      congrArg Prod.fst (congrFun (data i) j)
    have r : (c.tapes j).right = (d.tapes j).right := funext fun i =>
      congrArg Prod.snd (congrFun (data i) j)
    exact (show ∀ a b : Track, a.left = b.left → a.right = b.right → a = b from
      by rintro ⟨_,_⟩ ⟨_,_⟩ h g; congr) _ _ l r
  cases c
  cases d
  congr

theorem capacity (N k m : ℕ) :
    Fintype.card (Fin (N+1) × (Fin m → WG.Single.Cell k)) =
      (N+1)*3^(2*k*m) := by
  simp only [WG.Single.Cell,Letter,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fun]
  rw [pow_mul,pow_mul]
  rfl

/-- There can be no repeated configuration up to and including the first
occurrence of the desired endpoint. This bound counts actual transitions. -/
theorem first_visit {M : Table N k} {u v : Config N k}
    (done : ∃ n, run M n u = v) (s : ∀ i, WG.Single.Small (run M i u) m) :
    ∃ n < (N+1)*3^(2*k*m), run M n u = v ∧ ∀ i < n, run M i u ≠ v := by
  classical
  let n := Nat.find done
  have endp : run M n u = v := Nat.find_spec done
  have minimal : ∀ i < n, run M i u ≠ v := fun i lt => Nat.find_min done lt
  let f (i : Fin (n+1)) := columns m (run M i.val u)
  have apart (i j : Fin (n+1)) (lt : i < j) (e : f i = f j) : False := by
    have same := recover (s i) (s j) e
    apply minimal (i.val+(n-j.val)) (by omega)
    rw [run_add,same,← run_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt),endp]
  have inj : Function.Injective f := by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun g => apart j i g h.symm))
      (le_of_not_gt (fun g => apart i j g h))
  have total := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,capacity] at total
  exact ⟨n,total,endp,minimal⟩

variable {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool}

theorem Safe.first_time (h : Safe p hw z b L) :
    ∃ n < (cap p+1)*3^(2*width p*(2*L+1)),
      run (guarded p hw) n (first p z) = last p b ∧
      ∀ i < n, run (guarded p hw) i (first p z) ≠ last p b :=
  first_visit h.2.1 h.small

/-- In the guarded machine the terminal control is stationary. Thus the
first occurrence of the output agrees with the first halt. -/
theorem Safe.first_halt (h : Safe p hw z b L) :
    ∃ n < (cap p+1)*3^(2*width p*(2*L+1)),
      run (guarded p hw) n (first p z) = last p b ∧
      (run (guarded p hw) n (first p z)).pc.val = cap p ∧
      ∀ i < n, (run (guarded p hw) i (first p z)).pc.val ≠ cap p := by
  obtain ⟨n,le,e,early⟩ := h.first_time
  refine ⟨n,le,e,?_,fun i lt q => ?_⟩
  · rw [e]
    simp only [last,snap,point,min_self]
  let c := run (guarded p hw) i (first p z)
  have fixed (a : ℕ) : run (guarded p hw) a c = c := by
    induction a with
    | zero => rfl
    | succ a ih => rw [run,stableGuard hw c q,ih]
  have late := fixed (n-i)
  unfold c at late
  rw [←run_add,Nat.add_sub_of_le lt.le,e] at late
  exact early i lt late.symm

#print axioms recover
#print axioms capacity
#print axioms first_visit
#print axioms Safe.first_time
#print axioms Safe.first_halt
end FastLaw.TM.Motion
