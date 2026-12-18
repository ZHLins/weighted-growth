import GramChoice
namespace FastLaw.Hom
open Module WG.Height
variable {a d s : ℕ}
abbrev Request (d : ℕ) := List (Mat ℚ d) × Mat ℚ d

/-- All calls of the table-based membership test, in evaluation order. -/
def trace (A : Fin a → Mat ℚ d) :
    ℕ → List (Mat ℚ d) → List (Mat ℚ d) → List (Request d) :=
  Nat.rec (fun _ _ => []) (fun _ prev B Q => match Q with
    | [] => []
    | X::T => (B,X) :: (if reject (degree d) B X then prev B T
                    else prev (X::B) (children A X ++ T)))

def requests (A : Fin a → Mat ℚ d) : List (Request d) :=
  trace A ((capacity d + 1)*a) [] (List.ofFn A)

def Valid (A : Fin a → Mat ℚ d) (q : Request d) : Prop :=
  q.1.length ≤ capacity d ∧
  LinearIndependent ℚ (fun i => lift (degree d) (q.1.get i)) ∧
  (∀ i, q.1.get i ∈ short A (N d+1)) ∧ q.2 ∈ short A (N d+1)

theorem trace_spec (A : Fin a → Mat ℚ d) (k : ℕ) (B Q : List (Mat ℚ d))
    (len : B.length ≤ finrank ℚ (pool (degree d) B))
    (shortB : ∀ Y ∈ B, Y ∈ short A B.length)
    (shortQ : ∀ Y ∈ Q, Y ∈ short A (B.length + 1)) :
    (trace A k B Q).length ≤ k ∧ ∀ q ∈ trace A k B Q, Valid A q := by
  induction k generalizing B Q with
  | zero => exact ⟨le_rfl,by simp [trace]⟩
  | succ k ih =>
    cases Q with
    | nil => exact ⟨Nat.zero_le _,by simp [trace]⟩
    | cons X Q =>
      have le : B.length ≤ capacity d := len.trans (poolSize (degree d) B)
      have ln := le.trans (cap_le d)
      have valid : Valid A (B,X) :=
        ⟨le,(pool_independent B _).mpr len,
         fun i => longer A (shortB _ (List.get_mem _ _)) (ln.trans (Nat.le_succ _)),
         longer A (shortQ X List.mem_cons_self) (Nat.succ_le_succ ln)⟩
      change (List.cons (B,X) (if reject (degree d) B X then trace A k B Q
        else trace A k (X::B) (children A X ++ Q))).length ≤ k+1 ∧
        ∀ q ∈ (List.cons (B,X) (if reject (degree d) B X then trace A k B Q
          else trace A k (X::B) (children A X ++ Q))), Valid A q
      have step {l : List (Request d)} (h : l.length ≤ k ∧ ∀ q ∈ l, Valid A q) :
          ((B,X)::l).length ≤ k+1 ∧ ∀ q ∈ (B,X)::l, Valid A q :=
        ⟨Nat.succ_le_succ h.1,fun q hq =>
          (List.mem_cons.mp hq).elim (fun e => e.symm ▸ valid) (h.2 q)⟩
      split
      next =>
        exact step (ih B Q len shortB (fun Y hY => shortQ Y (List.mem_cons_of_mem _ hY)))
      next h =>
        have new : lift (degree d) X ∉ pool (degree d) B :=
          fun t => h ((reject_iff _ _ _ len).mpr t)
        have grow := poolGrowth B X new
        have hx := shortQ X List.mem_cons_self
        apply step
        refine ih _ _ (Nat.succ_le_of_lt (len.trans_lt grow)) ?_ ?_
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_cons.mp hY with rfl | old
          · exact hx
          exact longer A (shortB _ old) (Nat.le_succ _)
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_append.mp hY with head|tail
          · exact nextShort A hx Y head
          exact longer A (shortQ _ (List.mem_cons_of_mem _ tail)) (Nat.le_succ _)

theorem requests_spec (A : Fin a → Mat ℚ d) :
    (requests A).length ≤ (capacity d+1)*a ∧ ∀ q ∈ requests A, Valid A q := by
  apply trace_spec
  · exact Nat.zero_le _
  · simp
  · intro Y hY
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
    exact ⟨[i],by simp,by simp,by simp⟩

def tableFor (q : Request d) :=
  Bareiss.table (fun u v => gramEntry u v (degree d))
    (fun i => numerator (q.1.get i)) (numerator q.2)

def work (q : Request d) := (tableFor q).updates
def initialization (q : Request d) := Bareiss.cells (tableFor q).data
def total (A : Fin a → Mat ℚ d) (f : Request d → ℕ) := ((requests A).map f).sum

theorem amount (q : Request d) :
    work q = q.1.length * (q.1.length+1)^2 ∧
    initialization q = (q.1.length+1)^2 ∧
    (reject (degree d) q.1 q.2 = true ↔ (tableFor q).answer = 0) := by
  refine ⟨(Bareiss.table_correct _ _ _).2,Bareiss.cells_eq _,?_⟩
  simp only [reject,tableFor,decide_eq_true_eq]

theorem bound_total (A : Fin a → Mat ℚ d) (f : Request d → ℕ) (c : ℕ)
    (h : ∀ q, Valid A q → f q ≤ c) : total A f ≤ (N d+1)*a*c := by
  have point : ∀ l : List (Request d), (∀ q ∈ l, Valid A q) → (l.map f).sum ≤ l.length*c := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro p
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
      exact Nat.add_le_add (h q (p q List.mem_cons_self))
        (ih (fun r hr => p r (List.mem_cons_of_mem _ hr)))
  obtain ⟨len,good⟩ := requests_spec A
  apply (point _ good).trans
  exact Nat.mul_le_mul_right c (len.trans (Nat.mul_le_mul_right a (Nat.succ_le_succ (cap_le d))))

theorem table_work (A : Fin a → Mat ℚ d) :
    total A initialization ≤ (N d+1)^3*a ∧ total A work ≤ (N d+1)^4*a := by
  constructor
  · apply le_trans (bound_total A _ ((N d+1)^2) ?_) (le_of_eq (by ring))
    intro q h
    rw [(amount q).2.1]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (h.1.trans (cap_le d))) _
  · apply le_trans (bound_total A _ ((N d+1)^3) ?_) (le_of_eq (by ring))
    intro q h
    rw [(amount q).1,show (N d+1)^3 = (N d+1)*(N d+1)^2 by ring]
    have le := h.1.trans (cap_le d)
    exact Nat.mul_le_mul (le.trans (Nat.le_succ _)) (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)

#print axioms trace_spec
#print axioms requests_spec
#print axioms amount
#print axioms table_work
end FastLaw.Hom
