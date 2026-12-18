import Stable

namespace FastLaw
open WG.Statement WG.Rail WG.MathBridge WG.Linear WG.Law WG.MatrixRank

/-- Iterate (x²yx, xyx²). The common subword xyx and the two copies of x
on one end give two independent upper bounds on both new ranks. -/
def prepare {M : Type*} (m : M → M → M) (n : ℕ) : M → M → M × M :=
  Nat.rec (fun x y => (x,y))
    (fun _ step x y => step (m x (m (m x y) x)) (m (m (m x y) x) x)) n

def pairLaw {M : Type*} (m : M → M → M) (d k : ℕ) (x y : M) :=
  let b := prepare m d x y
  swaps m d (WG.Law.pow m b.1 k) (WG.Law.pow m b.2 k)

theorem prepare_next {M : Type*} (m : M → M → M) (n : ℕ) (x y : M) :
    prepare m (n+1) x y = prepare m n (m x (m (m x y) x)) (m (m (m x y) x) x) :=
  rfl

variable {M : Type} {m : M → M → M} {d s : ℕ} {A : Fin s → M}
    {e : M} {R : RankData m d}

theorem keep_quad {P : M → Prop} (mul : ∀ {x y}, P x → P y → P (m x y))
    (n : ℕ) {x y : M} (hx : P x) (hy : P y) :
    P (prepare m n x y).1 ∧ P (prepare m n x y).2 := by
  induction n generalizing x y with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    have b := mul (mul hx hy) hx
    exact ih (mul hx b) (mul b hx)

theorem quad_stabilize (S : Stable m e R) (n : ℕ) {x y : M}
    (rx : R.rank x ≤ n) (ry : R.rank y ≤ n) :
    ∃ p, m p p = p ∧ UnitAt m p (prepare m n x y).1 ∧ UnitAt m p (prepare m n x y).2 := by
  induction n generalizing x y with
  | zero => exact stabilize S 0 rx ry
  | succ n ih =>
    let b := m (m x y) x
    by_cases fixed : R.rank (m x x) = R.rank x ∧ R.rank b = R.rank x
    · obtain ⟨p,hp,l,r,rk⟩ := squareUnit S fixed.1
      have a := atUnit S hp l r rk.symm
      have c : UnitAt m p b := by
        apply atUnit S hp _ _ (fixed.2.trans rk.symm)
        · unfold b
          rw [← S.assoc,← S.assoc,l]
        · unfold b
          rw [S.assoc (m x y) x p,r]
      have closed : ∀ {u v}, UnitAt m p u → UnitAt m p v → UnitAt m p (m u v) :=
        fun {u v} hu hv => ((unitGroup m S.assoc p hp).m ⟨u,hu⟩ ⟨v,hv⟩).property
      exact ⟨p,hp,keep_quad (P:=UnitAt m p) closed n (closed a c) (closed c a)⟩
    · have h : min (R.rank (m x x)) (R.rank b) ≤ n := by
        have h₁ := R.leL x x
        have h₂ : R.rank b ≤ R.rank x := R.leR _ _
        omega
      have u : R.rank (m x b) ≤ R.rank (m x x) := by
        unfold b
        rw [S.assoc x y,← S.assoc]
        exact R.leL _ _
      have v : R.rank (m b x) ≤ R.rank (m x x) := by
        unfold b
        rw [S.assoc]
        exact R.leR _ _
      exact ih (x:=m x b) (y:=m b x) ((le_min u (R.leR x b)).trans h)
        ((le_min v (R.leL b x)).trans h)

theorem quad_from_local (S : Stable m e R) {k : ℕ}
    (h : ∀ p, m p p = p → ∀ {a b}, member m A a → member m A b →
      UnitAt m p a → UnitAt m p b →
      (swaps m d (WG.Law.pow m a k) (WG.Law.pow m b k)).1 =
      (swaps m d (WG.Law.pow m a k) (WG.Law.pow m b k)).2) :
    ∀ x y, member m A x → member m A y →
      (pairLaw m d k x y).1 = (pairLaw m d k x y).2 := by
  intro x y hx hy
  obtain ⟨p,hp,u,v⟩ := quad_stabilize S d (R.bound x) (R.bound y)
  obtain ⟨a,b⟩ := keep_quad (P:=member m A) (m:=m) (fun h k => member_mul S.assoc h k) d hx hy
  exact h p hp a b u v

theorem general (A : Fin s → Mat ℚ d) (_hd : 0 < d)
    (_nf : NoFreePair (mm (mathField ℚ)) A) (k : ℕ)
    (localSwap : ∀ p : Mat ℚ d, mm (mathField ℚ) p p = p → ∀ {a b},
      member (mm (mathField ℚ)) A a → member (mm (mathField ℚ)) A b →
      UnitAt (mm (mathField ℚ)) p a → UnitAt (mm (mathField ℚ)) p b →
      let op := mm (mathField ℚ) (d := d)
      (swaps op d (WG.Law.pow op a k) (WG.Law.pow op b k)).1 =
      (swaps op d (WG.Law.pow op a k) (WG.Law.pow op b k)).2) :
    ∀ x y, member (mm (mathField ℚ)) A x → member (mm (mathField ℚ)) A y →
      (pairLaw (mm (mathField ℚ)) d k x y).1 =
      (pairLaw (mm (mathField ℚ)) d k x y).2 :=
  quad_from_local (matrixStable (mathField ℚ) d) localSwap

theorem rationalQuad (A : Fin s → Mat ℚ d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField ℚ)) A) :
    ∀ x y, member (mm (mathField ℚ)) A x → member (mm (mathField ℚ)) A y →
      (pairLaw (mm (mathField ℚ)) d (ShortLaw.Q d - 1) x y).1 =
      (pairLaw (mm (mathField ℚ)) d (ShortLaw.Q d - 1) x y).2 :=
  general A hd nf _ (ShortLaw.localSwaps A hd nf)

#check quad_stabilize
#check general
#print axioms prepare_next
#print axioms keep_quad
#print axioms quad_stabilize
#print axioms quad_from_local
#print axioms general
#print axioms rationalQuad
end FastLaw
