import ShortC
import PathTest

namespace ShortLaw

universe u v
variable {K : Type u} [Field K] {d : ℕ}

def LocallySlow (S : Subsemigroup (Matrix (Fin d) (Fin d) K)) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ A : Fin s → Matrix (Fin d) (Fin d) K,
    (∀ i, A i ∈ S) → WG.Journal.Subexp A

theorem on_pair {M : Type u} [Monoid M] (p : Bool → M) :
    ∀ b, p b ∈ Subsemigroup.closure (Set.range (fun i : Fin 2 => p (decide (i = 1)))) := by
  intro b
  apply Subsemigroup.subset_closure
  cases b
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- No finite generating set for S is assumed. -/
theorem local_matrix (hd : 0 < d) (S : Subsemigroup (Matrix (Fin d) (Fin d) K)) :
    LocallySlow S ↔ ¬ WG.Journal.FreeInside S := by
  constructor
  · rintro slow ⟨p,hp,inj⟩
    let A := fun i : Fin 2 => p (decide (i = 1))
    have sl := slow 2 (by decide) A (fun _ => hp _)
    exact ((WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd (by decide)).1).mp sl
      ⟨p,on_pair p,inj⟩
  · intro nf s hs A mem
    apply ((WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd hs).1).mpr
    rintro ⟨p,hp,inj⟩
    have sub : Subsemigroup.closure (Set.range A) ≤ S := by
      apply Subsemigroup.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem i
    exact nf ⟨p,fun i => sub (hp i),inj⟩

theorem local_rational (hd : 0 < d) (S : Subsemigroup (Matrix (Fin d) (Fin d) ℚ)) :
    LocallySlow S ↔ ∀ p : Bool → Matrix (Fin d) (Fin d) ℚ, (∀ i, p i ∈ S) →
      ((pair d).1.map p).prod = ((pair d).2.map p).prod := by
  constructor
  · intro slow p hp
    let A := fun i : Fin 2 => p (decide (i = 1))
    exact common d hd 2 (by decide) A (slow _ (by decide) A (fun _ => hp _)) p (on_pair p)
  · intro h
    apply (local_matrix hd S).mpr
    rintro ⟨p,mem,inj⟩
    obtain ⟨a,b,ne,_⟩ := pairInfo d
    exact ne (inj _ _ a b (h p mem))

theorem unbounded {F : ℕ → Type} [∀ n, Field (F n)] {ι : Type v} {x y : List ι}
    (large : ∀ n : ℕ, ∃ d, n ≤ d ∧ Constants.Common (F d) d x y) : x = y := by
  obtain ⟨d,hd,h⟩ := large (x.length + 1)
  by_contra ne
  have := (path_bound h ne).1
  omega

#check local_matrix
#check local_rational
#check unbounded
#print axioms on_pair
#print axioms local_matrix
#print axioms local_rational
#print axioms unbounded
end ShortLaw
