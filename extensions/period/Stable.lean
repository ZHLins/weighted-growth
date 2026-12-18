import ShortC

namespace FastLaw
open WG.Statement WG.Rail WG.MathBridge WG.Linear WG.Law WG.MatrixRank

/-- First force both entries into a common local subgroup, then apply
the power and swap operations only once. -/
def make {M : Type*} (op : M → M → M) (d k : ℕ) (x y : M) :=
  let b := law op 1 0 d x y
  swaps op d (WG.Law.pow op b.1 k) (WG.Law.pow op b.2 k)

variable {M : Type} {m : M → M → M} {d s : ℕ} {A : Fin s → M}
    {e : M} {R : RankData m d}

/-- Any number of the preliminary rounds preserves multiplicative closure. -/
theorem keep {P : M → Prop} (mul : ∀ {x y}, P x → P y → P (m x y))
    (n : ℕ) {x y : M} (hx : P x) (hy : P y) :
    P (law m 1 0 n x y).1 ∧ P (law m 1 0 n x y).2 := by
  induction n generalizing x y with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    have a := mul (mul hx hx) hx
    have b := mul (mul hx hy) hx
    exact ih (mul a b) (mul b a)

/-- Along a branch of strict rank drops both outputs reach rank zero.
The rank-zero element itself is an idempotent and a unit at itself. -/
theorem stabilize (S : Stable m e R) (n : ℕ) {x y : M}
    (rx : R.rank x ≤ n) (ry : R.rank y ≤ n) :
    ∃ p, m p p = p ∧ UnitAt m p (law m 1 0 n x y).1 ∧ UnitAt m p (law m 1 0 n x y).2 := by
  induction n generalizing x y with
  | zero =>
    have xy : x = y := R.zero x y (by omega) (by omega)
    subst y
    have id : m x x = x := R.zero _ _ ((R.leL x x).trans rx |> Nat.eq_zero_of_le_zero)
      (Nat.eq_zero_of_le_zero rx)
    have h : UnitAt m x x := ⟨id,id,x,id,id,id,id⟩
    exact ⟨x,id,h,h⟩
  | succ n ih =>
    let a := m (m x x) x
    let b := m (m x y) x
    by_cases fixed : R.rank a = R.rank x ∧ R.rank b = R.rank x
    · obtain ⟨p,hp,_,_,ha,hb⟩ := sandwiches S (x:=x) (y:=y) fixed.1 fixed.2
      have closed : ∀ {u v}, UnitAt m p u → UnitAt m p v → UnitAt m p (m u v) :=
        fun {u v} hu hv => ((unitGroup m S.assoc p hp).m ⟨u,hu⟩ ⟨v,hv⟩).property
      exact ⟨p,hp,keep (P:=UnitAt m p) closed n (closed ha hb) (closed hb ha)⟩
    · have h : min (R.rank a) (R.rank b) ≤ n := by
        have h₁ : R.rank a ≤ R.rank x := R.leR _ _
        have h₂ : R.rank b ≤ R.rank x := R.leR _ _
        omega
      exact ih (x:=m a b) (y:=m b a) ((le_min (R.leL a b) (R.leR a b)).trans h)
        ((le_min (R.leR b a) (R.leL b a)).trans h)

theorem from_local (S : Stable m e R) {k : ℕ}
    (h : ∀ p, m p p = p → ∀ {a b}, member m A a → member m A b →
      UnitAt m p a → UnitAt m p b →
      (swaps m d (WG.Law.pow m a k) (WG.Law.pow m b k)).1 =
      (swaps m d (WG.Law.pow m a k) (WG.Law.pow m b k)).2) :
    ∀ x y, member m A x → member m A y →
      (make m d k x y).1 = (make m d k x y).2 := by
  intro x y hx hy
  obtain ⟨p,hp,u,v⟩ := stabilize S d (R.bound x) (R.bound y)
  obtain ⟨a,b⟩ := keep (P:=member m A) (m:=m) (fun h k => member_mul S.assoc h k) d hx hy
  exact h p hp a b u v

theorem rationalLaw (A : Fin s → Mat ℚ d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField ℚ)) A) :
    ∀ x y, member (mm (mathField ℚ)) A x → member (mm (mathField ℚ)) A y →
      (make (mm (mathField ℚ)) d (ShortLaw.Q d - 1) x y).1 =
      (make (mm (mathField ℚ)) d (ShortLaw.Q d - 1) x y).2 := by
  apply from_local (matrixStable (mathField ℚ) d)
  exact fun p hp _ _ hx hy ux uy => ShortLaw.localSwaps A hd nf p hp hx hy ux uy

#check stabilize
#check rationalLaw
#print axioms keep
#print axioms stabilize
#print axioms from_local
#print axioms rationalLaw
end FastLaw
