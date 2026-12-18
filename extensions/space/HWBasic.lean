import HWPath

namespace FastLaw.TM.Motion
open WG.Tape WG.Multi

variable {N k L a i e : ℕ} {P : ℕ → Instr} {s : Store}

theorem shift_of (ts : Fin k → Track) (ha : a ≤ N) {op : Instr} (h : P a = op)
    (j : Fin k) :
    shift (table N k P) ⟨point N a,ts⟩ j =
      delta (motion j.val (scanned (ts j)) op).2 := by
  have q : (point N a).val = a := Nat.min_eq_left ha
  simp only [shift,table,q,h]

theorem Route.go (b : Caps L s) (ha : a ≤ N) (h : P a = .go e) :
    Route L (table N k P) (snap N k a s) (snap N k e s) s s := by
  refine Route.still b (WG.Multi.go s ha h) (fun j => ?_)
  rw [snap,shift_of _ ha h]
  rfl

theorem Route.test (b : Caps L s) {y n : ℕ} (ha : a ≤ N) (hi : i < k)
    (h : P a = .test i y n) :
    Route L (table N k P) (snap N k a s) (snap N k (if top s i then y else n) s) s s := by
  refine Route.still b (WG.Multi.test s ha hi h) (fun j => ?_)
  rw [snap,shift_of _ ha h]
  rfl

theorem Route.pop (b : Caps L s) (ha : a ≤ N) (h : P a = .pop i e) :
    Route L (table N k P) (snap N k a s)
      (snap N k e (put s i (s i).tail)) s (put s i (s i).tail) := by
  refine Route.one b (BRun.dst (.pop b)) (WG.Multi.pop s ha h) (fun j => ?_)
  rw [snap,shift_of _ ha h]
  by_cases eq : j.val = i
  · simp only [motion,eq,ite_true,location,put,Function.update_self]
    cases s i with
    | nil => rfl
    | cons x xs =>
      change -((x::xs).length:ℤ) + 1 = -(xs.length:ℤ)
      rw [List.length_cons]
      omega
  simp only [motion,ite_eq_right eq,location,put,Function.update_of_ne eq,delta,add_zero]

theorem Route.push {b : Bool} (c : Caps L s) (d : Caps L (put s i (b::s i)))
    (ha : a+1 ≤ N) (h : P a = .left i (a+1)) (g : P (a+1) = .write i b e) :
    Route L (table N k P) (snap N k a s)
      (snap N k e (put s i (b::s i))) s (put s i (b::s i)) := by
  have left (j : Fin k) : location s j + shift (table N k P) (snap N k a s) j =
      location (put s i (b::s i)) j := by
    rw [snap,shift_of _ (Nat.le_of_succ_le ha) h]
    by_cases eq : j.val = i
    · simp only [motion,eq,ite_true,location,put,Function.update_self,delta,List.length_cons]
      omega
    simp only [motion,ite_eq_right eq,location,put,Function.update_of_ne eq,delta,add_zero]
  have write (j : Fin k) : shift (table N k P)
      (WG.Multi.next (table N k P) (snap N k a s)) j = 0 := by
    rw [snap,tick _ (Nat.le_of_succ_le ha) h]
    simp only [dest]
    rw [shift_of _ ha g]
    by_cases eq : j.val = i <;> simp only [motion,eq,ite_true,ite_false,delta]
  refine ⟨2,WG.Multi.push s ha h g,fun j => ?_,fun j l le => ?_⟩
  · simp only [head,write,add_zero,left]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl|rfl|rfl
  · simp only [head,add_zero]
    exact at_deck c j
  · simp only [head,add_zero,left]
    exact at_deck d j
  simp only [head,write,add_zero,left]
  exact at_deck d j

#print axioms Route.go
#print axioms Route.test
#print axioms Route.pop
#print axioms Route.push
end FastLaw.TM.Motion
