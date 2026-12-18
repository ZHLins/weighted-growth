import HomSpace

namespace FastLaw.Hom
open Module
variable {d s L : ℕ}

abbrev Vec (d L : ℕ) := Sym (Slot d) L → ℚ

def lift (L : ℕ) (X : Mat ℚ d) : Vec d L := fun t => mono t X

theorem vecSize (d L : ℕ) : finrank ℚ (Vec d L) = bound d L := by
  rw [Module.finrank_pi,Sym.card_sym_eq_choose,
    Fintype.card_prod,Fintype.card_fin]
  unfold bound
  congr 1

def project (d L : ℕ) : Module.Dual ℚ (space ℚ d L) →ₗ[ℚ] Vec d L where
  toFun F := fun t => F ⟨_,monomial t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projectInjective (d L : ℕ) : Function.Injective (project d L) := by
  intro F G same
  apply LinearMap.ext
  rintro ⟨f,hf⟩
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t,rfl⟩ := h
    exact congrFun same t
  | zero => exact (map_zero F).trans (map_zero G).symm
  | add x y hx hy a b =>
    change F (⟨x,hx⟩ + ⟨y,hy⟩) = G (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,a,b]
  | smul a x hx h =>
    change F (a • ⟨x,hx⟩) = G (a • ⟨x,hx⟩)
    rw [map_smul,map_smul,h]

def pool (L : ℕ) (B : List (Mat ℚ d)) : Submodule ℚ (Vec d L) :=
  Submodule.span ℚ {x | x ∈ B.map (lift L)}

theorem sampleFromLift (B : List (Mat ℚ d)) (X : Mat ℚ d)
    (inB : lift L X ∈ pool L B) :
    sample L X ∈ Submodule.span ℚ (sample L '' {Y | Y ∈ B}) := by
  have eq : {x | x ∈ B.map (lift L)} =
      project d L '' (sample L '' {Y | Y ∈ B}) := by
    ext x
    constructor
    · intro h
      obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨_,⟨Y,hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨Y,hy,rfl⟩,rfl⟩
      exact List.mem_map.mpr ⟨Y,hy,rfl⟩
  rw [pool,eq,← Submodule.map_span] at inB
  obtain ⟨F,hF,same⟩ := inB
  have h : F = sample L X := projectInjective d L same
  exact h ▸ hF

theorem poolMono (L : ℕ) (B : List (Mat ℚ d)) (X : Mat ℚ d) :
    pool L B ≤ pool L (X::B) := by
  apply Submodule.span_mono
  exact fun _ h => List.mem_cons_of_mem _ h

theorem poolSelf (L : ℕ) (B : List (Mat ℚ d)) (X : Mat ℚ d) :
    lift L X ∈ pool L (X::B) :=
  Submodule.subset_span List.mem_cons_self

theorem poolSize (L : ℕ) (B : List (Mat ℚ d)) :
    finrank ℚ (pool L B) ≤ bound d L :=
  (Submodule.finrank_le _).trans (vecSize _ _).le

theorem poolGrowth (B : List (Mat ℚ d)) (X : Mat ℚ d)
    (h : lift L X ∉ pool L B) :
    finrank ℚ (pool L B) < finrank ℚ (pool L (X::B)) :=
  Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (poolMono L B X) fun le => h (le (poolSelf L B X)))

variable (A : Fin s → Mat ℚ d)

def children (A : Fin s → Mat ℚ d) (X : Mat ℚ d) := List.ofFn (fun i => X * A i)

def run (A : Fin s → Mat ℚ d) (_L : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool) :
    ℕ → List (Mat ℚ d) → List (Mat ℚ d) → List (Mat ℚ d) :=
  Nat.rec (fun B _ => B) (fun _ rec B Q => match Q with
    | [] => B
    | X::T => if test B X then rec B T else rec (X::B) (children A X ++ T))

theorem run_cons (test : List (Mat ℚ d) → Mat ℚ d → Bool) (k : ℕ)
    (B Q : List (Mat ℚ d)) (X : Mat ℚ d) :
    run A L test (k+1) B (X::Q) =
      if test B X then run A L test k B Q else run A L test k (X::B) (children A X ++ Q) := rfl

def select (A : Fin s → Mat ℚ d) (L : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool) :
    List (Mat ℚ d) :=
  run A L test ((bound d L + 1)*s) [] (List.ofFn A)

def Ready (A : Fin s → Mat ℚ d) (L : ℕ) (B Q : List (Mat ℚ d)) : Prop :=
  ∀ X, (X ∈ List.ofFn A ∨ ∃ Y ∈ B, X ∈ children A Y) →
    X ∈ Q ∨ lift L X ∈ pool L B

theorem skipped {B Q : List (Mat ℚ d)} {X : Mat ℚ d}
    (r : Ready A L B (X::Q)) (h : lift L X ∈ pool L B) :
    Ready A L B Q := by
  intro Y hy
  rcases r Y hy with m | a
  · rcases List.mem_cons.mp m with rfl | m'
    · exact .inr h
    · exact .inl m'
  exact .inr a

theorem retained {B Q : List (Mat ℚ d)} {X : Mat ℚ d}
    (r : Ready A L B (X::Q)) :
    Ready A L (X::B) (children A X ++ Q) := by
  intro Y hy
  by_cases m : Y ∈ children A X
  · exact .inl (List.mem_append.mpr (.inl m))
  have old : Y ∈ List.ofFn A ∨ ∃ Z ∈ B, Y ∈ children A Z := by
    rcases hy with h | ⟨Z,hz,e⟩
    · exact .inl h
    rcases List.mem_cons.mp hz with rfl | h
    · contradiction
    exact .inr ⟨Z,h,e⟩
  rcases r Y old with mem | a
  · rcases List.mem_cons.mp mem with rfl | h
    · exact .inr (poolSelf _ _ _)
    · exact .inl (List.mem_append.mpr (.inr h))
  exact .inr (poolMono L B X a)

theorem done {B : List (Mat ℚ d)} (r : Ready A L B []) :
    Covers A L {x | x ∈ B} := by
  apply coverByExtension
  · intro i
    exact sampleFromLift _ _ ((r _ (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))).resolve_left
      (by simp))
  · intro i X hx
    exact sampleFromLift _ _ ((r _ (.inr ⟨X,hx,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)).resolve_left
      (by simp))

end FastLaw.Hom

namespace FastLaw.Hom
open Module
variable {d s L : ℕ} (A : Fin s → Mat ℚ d)

theorem longer {X : Mat ℚ d} {k k' : ℕ} (h : X ∈ short A k) (le : k ≤ k') :
    X ∈ short A k' := by
  obtain ⟨w,nw,len,rfl⟩ := h
  exact ⟨w,nw,len.trans le,rfl⟩

theorem nextShort {X : Mat ℚ d} {k : ℕ} (h : X ∈ short A k)
    (Y : Mat ℚ d) (m : Y ∈ children A X) : Y ∈ short A (k+1) := by
  obtain ⟨w,nw,len,rfl⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact ⟨w++[i],by simp,by simpa using len,by simp⟩

theorem fuelInsert (Q : List (Mat ℚ d)) (X : Mat ℚ d) {n b p r : ℕ}
    (room : (X::Q).length + (n-b)*s ≤ r+1) (larger : b < p) (limit : p ≤ n) :
    (children A X ++ Q).length + (n-p)*s ≤ r := by
  have cmp := Nat.mul_le_mul_right s (show n-p+1 ≤ n-b by omega)
  rw [Nat.add_mul,one_mul] at cmp
  rw [List.length_cons] at room
  rw [List.length_append,children,List.length_ofFn]
  omega

def Complete (A : Fin s → Mat ℚ d) (L : ℕ) (B : List (Mat ℚ d)) : Prop :=
  B.length ≤ bound d L ∧ (∀ X ∈ B, X ∈ short A (bound d L)) ∧
    Covers A L {x | x ∈ B}

theorem finish {B : List (Mat ℚ d)}
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ short A B.length) (r : Ready A L B []) : Complete A L B := by
  have hb := len.trans (poolSize L B)
  exact ⟨hb,fun Y hY => longer A (shortB Y hY) hb, done A r⟩

theorem runComplete (L : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (correct : ∀ xs y, xs.length ≤ finrank ℚ (pool L xs) → (test xs y = true ↔ lift L y ∈ pool L xs))
    (k : ℕ) (B Q : List (Mat ℚ d))
    (fuel : Q.length + (bound d L - finrank ℚ (pool L B))*s ≤ k)
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ short A B.length)
    (shortQ : ∀ Y ∈ Q, Y ∈ short A (B.length + 1))
    (r : Ready A L B Q) :
    Complete A L (run A L test k B Q) := by
  induction k generalizing B Q with
  | zero =>
    have q0 : Q.length = 0 := by omega
    have q := List.length_eq_zero_iff.mp q0
    subst Q
    exact finish A len shortB r
  | succ k ih =>
    cases Q with
    | nil => exact finish A len shortB r
    | cons X Q =>
      rw [run_cons]
      split
      next h =>
        rw [List.length_cons] at fuel
        exact ih B Q (by omega) len shortB
          (fun Y hY => shortQ Y (List.mem_cons_of_mem _ hY))
          (skipped A r ((correct _ _ len).mp h))
      next h =>
        have new : lift L X ∉ pool L B := fun t => h ((correct _ _ len).mpr t)
        have grow := poolGrowth B X new
        have last := poolSize L (X::B)
        have hx := shortQ X List.mem_cons_self
        refine ih _ _ (fuelInsert A Q X fuel grow last) ?_ ?_ ?_ (retained A r)
        · rw [List.length_cons]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt len grow)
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

theorem selected (L : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (correct : ∀ xs y, xs.length ≤ finrank ℚ (pool L xs) → (test xs y = true ↔ lift L y ∈ pool L xs)) :
    Complete A L (select A L test) := by
  apply runComplete A L test correct
  · rw [List.length_ofFn,Nat.add_mul,one_mul,Nat.add_comm s]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.sub_le _ _)) _
  · exact Nat.zero_le _
  · simp
  · intro Y hY
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
    exact ⟨[i],by simp,by simp,by simp⟩
  · rintro X (h|⟨Y,h,_⟩)
    · exact .inl h
    · simp at h

#print axioms vecSize
#print axioms sampleFromLift
#print axioms poolGrowth
#print axioms done
#print axioms runComplete
#print axioms selected
end FastLaw.Hom
