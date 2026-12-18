import FullLength

/- A single labelled path separates its label from every other word.
   Its transition semigroup is nilpotent over every field. -/
namespace ShortLaw
open Constants
noncomputable section

namespace Path
variable (K : Type) [Field K] (w : List Bool)

abbrev Vertex (w : List Bool) := Fin (w.length+1)
abbrev Space (K : Type) (w : List Bool) := Vertex w → K
abbrev End (K : Type) [Field K] (w : List Bool) := Module.End K (Space K w)

/-- One edge of the path, acting on functions by pullback. -/
def letter (b : Bool) : End K w where
  toFun f i := if h : i.val < w.length then
      if w[i.val] = b then f ⟨i.val+1,by omega⟩ else 0
    else 0
  map_add' f g := by
    funext i
    rw [Pi.add_apply]
    split
    · split <;> simp
    · simp
  map_smul' c f := by
    funext i
    rw [Pi.smul_apply]
    split
    · split <;> simp
    · simp

theorem apply_letter (b : Bool) (f : Space K w) (i : Vertex w) :
    letter K w b f i = if h : i.val < w.length then
      if w[i.val] = b then f ⟨i.val+1,by omega⟩ else 0
    else 0 := rfl

def sink (i : Vertex w) : K := if w.drop i.val = [] then 1 else 0

/-- A suffix is recognized exactly at its starting vertex. -/
theorem read (v : List Bool) (i : Vertex w) :
    (v.map (letter K w)).prod (sink K w) i = if w.drop i.val = v then 1 else 0 := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,apply_letter]
    by_cases h : i.val < w.length
    · rw [dite_eq_left h,List.drop_eq_getElem_cons h]
      simp only [List.cons.injEq,ih]
      by_cases hb : w[i.val] = b <;> simp [hb]
    · rw [dite_eq_right h,List.drop_eq_nil_iff.mpr (by omega)]
      simp

def Vanish (r : ℕ) (f : Space K w) : Prop :=
  ∀ i : Vertex w, w.length < i.val+r → f i = 0

def Advances (g : End K w) : Prop :=
  ∀ r f, Vanish K w r f → Vanish K w (r+1) (g f)

theorem advances_letter (b : Bool) : Advances K w (letter K w b) := by
  intro r f hf i hi
  rw [apply_letter]
  split
  · split
    · exact hf _ (by dsimp;omega)
    · rfl
  · rfl

theorem advances_mul {g h : End K w} (hg : Advances K w g) (hh : Advances K w h) :
    Advances K w (g*h) := by
  intro r f hf i hi
  exact hg _ _ (hh _ _ hf) i (by omega)

theorem nilpotent {g : End K w} (hg : Advances K w g) : g^(w.length+1) = 0 := by
  apply LinearMap.ext
  intro f
  have go (r : ℕ) : Vanish K w r ((g^r) f) := by
    induction r with
    | zero => exact fun i h => False.elim (by omega)
    | succ r ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact hg r _ ih
  exact funext fun i => go (w.length+1) i (by omega)

theorem slow {d : ℕ} (hd : 0 < d) (f : End K w →* Square K d) :
    WG.Journal.Subexp (two (f ∘ letter K w)) := by
  let R : Subsemigroup (Square K d) := {
    carrier := {x | ∃ g, Advances K w g ∧ f g = x}
    mul_mem' := by
      rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      exact ⟨g*h,advances_mul K w hg hh,map_mul _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two (f ∘ letter K w))) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,advances_letter K w (decide (i=1)),rfl⟩
  have h := WG.Public.matrix (two (f ∘ letter K w)) hd (by decide)
  apply ((WG.Journal.real_ball_iff _).trans (h.1.trans h.2)).mpr
  refine ⟨List.replicate (w.length+1) false,List.replicate (w.length+1) true,
    by simp,by simp,by simp [List.replicate_succ],?_⟩
  intro p hp
  obtain ⟨g,hg,eg⟩ := le (hp false)
  obtain ⟨k,hk,ek⟩ := le (hp true)
  rw [List.map_replicate,List.map_replicate,List.prod_replicate,List.prod_replicate,
    ← eg,← ek,← map_pow,← map_pow,nilpotent K w hg,nilpotent K w hk]

theorem unique {d : ℕ} {v : List Bool} (law : Common K d w v) (short : w.length < d) :
    w = v := by
  have dim : Module.finrank K (Space K w) ≤ d := by
    simpa [Space,Vertex,Module.finrank_pi] using Nat.succ_le_of_lt short
  obtain ⟨padMap,inj⟩ := pad K dim
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K (Space K w))
  let f := padMap.comp e.toMonoidHom
  have faithful : Function.Injective f := inj.comp e.injective
  have eq : (w.map (letter K w)).prod = (v.map (letter K w)).prod := by
    apply faithful
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply law 2 (by decide) _ (slow K w (by omega) f)
    intro i
    apply Subsemigroup.subset_closure
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  let start : Vertex w := ⟨0,Nat.succ_pos _⟩
  have test := read K w w start
  rw [eq,read] at test
  by_contra ne
  simp [start,ne] at test

end Path

variable {K : Type} [Field K] {ι : Type*} {d : ℕ} {u v : List ι}

theorem short_unique (law : Common K d u v) (short : u.length < d) : u = v := by
  apply WG.Short.binary_maps
  intro f
  apply Path.unique K (u.map f) _ (by simpa using short)
  intro s hs A hA p hp
  rw [List.map_map,List.map_map]
  exact law s hs A hA (p ∘ f) (fun i => hp (f i))

/-- Both sides of any nontrivial law have length at least the matrix dimension. -/
theorem path_bound (law : Common K d u v) (ne : u ≠ v) : d ≤ u.length ∧ d ≤ v.length := by
  have rev : Common K d v u := fun s hs A h p hp => (law s hs A h p hp).symm
  exact ⟨le_of_not_gt (fun h => ne (short_unique law h)),
    le_of_not_gt (fun h => ne (short_unique rev h).symm)⟩

#check path_bound
#print axioms Path.read
#print axioms Path.nilpotent
#print axioms Path.slow
#print axioms Path.unique
#print axioms short_unique
#print axioms path_bound
end
end ShortLaw
