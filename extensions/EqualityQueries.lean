import Threshold
import FreeReal

/- A decision procedure sees the generators only through equality queries
   on their products. There is no common bound on the number of queries,
   on the length of words, or on the size of the state space. -/
namespace Constants
variable {d : ℕ}

abbrev Pair (d : ℕ) := Bool → Square ℝ d
def agrees (p q : Pair d) (S : Set (List Bool)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ((u.map p).prod = (v.map p).prod ↔
                        (u.map q).prod = (v.map q).prod)

def isFree (p : Pair d) : Prop :=
  Function.Injective (fun w : List Bool => (w.map p).prod)

theorem free_fast {p : Pair d} (hd : 0 < d) (free : isFree p) :
    ¬ WG.Journal.Subexp (two p) := by
  intro h
  have nf := ((WG.Journal.real_ball_iff _).trans (WG.Public.matrix _ hd (by decide)).1).mp h
  refine nf ⟨p,?_,fun _ _ _ _ e => free e⟩
  intro i
  apply Subsemigroup.subset_closure
  change ∃ j, two p j = p i
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem indistinguishable (hd : 3 ≤ d) {p : Pair d} (free : isFree p)
    {S : Set (List Bool)} (hs : S.Finite) :
    ∃ q : Pair d, (∀ i, IsUnit (q i)) ∧ WG.Journal.Subexp (two q) ∧ agrees p q S := by
  obtain ⟨q,unit,slow,inj⟩ := real_balls hd hs
  refine ⟨q,unit,slow,?_⟩
  intro u hu v hv
  exact ⟨fun e => by rw [free e], fun e => by rw [inj hu hv e]⟩

universe u
variable {σ : Type u}

/-- A state either returns an answer or requests an equality and supplies
    a next state for each of its two possible answers. -/
abbrev Step (σ : Type u) := σ → Bool ⊕ (List Bool × List Bool × (Bool → σ))

inductive Returns (step : Step σ) (p : Pair d) : σ → Bool → Prop
  | done {s b} : step s = .inl b → Returns step p s b
  | yes {s u v k b} : step s = .inr (u,v,k) → (u.map p).prod = (v.map p).prod →
      Returns step p (k true) b → Returns step p s b
  | no {s u v k b} : step s = .inr (u,v,k) → (u.map p).prod ≠ (v.map p).prod →
      Returns step p (k false) b → Returns step p s b

theorem trace {step : Step σ} {p : Pair d} {s : σ} {b : Bool}
    (run : Returns step p s b) :
    ∃ S : Set (List Bool), S.Finite ∧ ∀ q, agrees p q S → Returns step q s b := by
  induction run with
  | done h => exact ⟨∅,Set.finite_empty,fun _ _ => .done h⟩
  | @yes s u v k b h e _ ih =>
    obtain ⟨S,fin,rec⟩ := ih
    refine ⟨insert u (insert v S),(fin.insert v).insert u,?_⟩
    intro q eq
    exact .yes h ((eq u (by simp) v (by simp)).mp e)
      (rec q (fun x hx y hy => eq x (Or.inr (Or.inr hx)) y (Or.inr (Or.inr hy))))
  | @no s u v k b h e _ ih =>
    obtain ⟨S,fin,rec⟩ := ih
    refine ⟨insert u (insert v S),(fin.insert v).insert u,?_⟩
    intro q eq
    exact .no h (fun he => e ((eq u (by simp) v (by simp)).mpr he))
      (rec q (fun x hx y hy => eq x (Or.inr (Or.inr hx)) y (Or.inr (Or.inr hy))))

/-- Even a one-sided certificate of failure of subexponential growth
    cannot terminate on a free pair if sound on invertible inputs. -/
theorem no_fast_certificate (hd : 3 ≤ d) (step : Step σ) (start : σ)
    (sound : ∀ q : Pair d, (∀ i, IsUnit (q i)) → Returns step q start false →
      ¬ WG.Journal.Subexp (two q)) {p : Pair d} (free : isFree p) :
    ¬ Returns step p start false := by
  intro run
  obtain ⟨_,hs,rep⟩ := trace run
  obtain ⟨q,unit,slow,agr⟩ := indistinguishable hd free hs
  exact sound q unit (rep q agr) slow

/-- True is the verdict of subexponential growth. Completeness for the
    other verdict already contradicts soundness. -/
theorem no_equality_decider (hd : 3 ≤ d) (step : Step σ) (start : σ) :
    ¬ (∀ p : Pair d, (∀ i, IsUnit (p i)) →
      (Returns step p start false ↔ ¬ WG.Journal.Subexp (two p))) := by
  intro dec
  obtain ⟨p,hp,inj⟩ := real_free (by omega : 2 ≤ d)
  exact no_fast_certificate hd step start (fun q hq => (dec q hq).mp) (p := p) inj
    ((dec p hp).mpr (free_fast (by omega) inj))

#print Step
#print agrees
#check indistinguishable
#check no_fast_certificate
#check no_equality_decider
#print axioms indistinguishable
#print axioms trace
#print axioms no_fast_certificate
#print axioms no_equality_decider
end Constants
