import Cost
namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen

/-- The leading packet is the remaining iteration count in unary.
The next packet holds the current state. -/
def cycleBody (p : Op) := Op.seq (.pop 0) (.seq (.pop 0) (dip p))
def cycle (p : Op) := Op.seq (.loop 0 (cycleBody p)) (.pop 0)

theorem cycle_loop (p : Op) (v : ℕ → Bits) (n T j r : ℕ) (e : j+r=n)
    (step : ∀ k < n, Pass p (digits (v k)) (digits (v (k+1))) T) :
    Pass (.loop 0 (cycleBody p)) (digits (un r) ++ digits (v j))
      (false :: digits (v n)) (r*(T+18*n+17)+1) := by
  induction r generalizing j with
  | zero =>
    rw [Nat.add_zero] at e
    subst j
    rw [zero_mul,zero_add]
    exact fun _ => Runs.stop rfl
  | succ r ih =>
    have ne : j < n := by omega
    have one : Pass (cycleBody p) (digits (un (r+1)) ++ digits (v j))
        (digits (un r) ++ digits (v (j+1))) (T+18*r+16) := by
      have a := (step j ne).dipWord (un r)
      have c := (cut true _).thenDo ((cut true _).thenDo a)
      rw [show (un r).length = r by simp [un]] at c
      rw [show 1+(1+(T+18*r+12)+1)+1=T+18*r+16 by omega] at c
      exact c
    intro tail
    have t := Runs.more (i:=0) (by rfl) (one tail) (ih (j+1) (by omega) tail)
    apply t.le
    rw [Nat.succ_mul r (T+18*n+17)]
    omega

theorem cycle_pass (p : Op) (v : ℕ → Bits) (n T : ℕ)
    (step : ∀ k < n, Pass p (digits (v k)) (digits (v (k+1))) T) :
    Pass (cycle p) (digits (un n) ++ digits (v 0))
      (digits (v n)) (n*(T+18*n+17)+1+1+1) :=
  (cycle_loop p v n T 0 n (Nat.zero_add n) step).thenDo (cut false _)

variable {ι : Type} {b n : ι → ℕ} {x : ι → Bits}
abbrev Ix (n : ι → ℕ) := {a : ι × ℕ // a.2 < n a.1}
abbrev subB (b n : ι → ℕ) := fun j : Ix n => b j.val.1

/-- The uniform step program only needs to work on reachable states. -/
theorem run_cycle {v : ι → ℕ → Bits} (hn : Small b n)
    (step : F (subB b n) (fun j => v j.val.1 j.val.2)
      (fun j => v j.val.1 (j.val.2+1))) :
    Raw b (fun i => digits (un (n i)) ++ digits (v i 0)) (fun i => digits (v i (n i))) := by
  obtain ⟨_,p,t,⟨k,e⟩,h⟩ := step
  have sz : Small b (fun i => (b i+2)^k) := ⟨k,fun _ => le_rfl⟩
  have time := hn.mul ((sz.add ((Small.num b 18).mul hn)).add (Small.num b 17))
  have c := Small.num b 1
  refine ⟨cycle p,_,((time.add c).add c).add c,fun i => cycle_pass p (v i) _ _ ?_⟩
  intro j hj
  exact (h ⟨(i,j),hj⟩).le (e _)

#print axioms cycle_pass
#print axioms run_cycle
end FastLaw.TM
