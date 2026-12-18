import Iter
import Branch

namespace FastLaw.TM
open WG.Tape WG.Gen
variable {ι : Type} {b n m : ι → ℕ} {x : ι → Bits}

theorem F.minus (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (m i-n i)) := by
  have size := a.dst.number.sub (fun j : Ix n => j.val.1)
  refine c.scan (s := fun i k => un (m i-k)) a
    ((size.mono (fun _ => Nat.sub_le _ _)).unary) ?_
  intro κ j k u _ _ _ v
  exact v.tail.congr fun i => by simp [un,Nat.sub_sub]

theorem F.natLt (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => [decide (m i < n i)]) :=
  (c.minus a).nonempty.congr fun i => by
    by_cases e : m i < n i <;>
      simp [un,Nat.sub_eq_zero_iff_le,e,show n i ≤ m i ↔ ¬ m i < n i from not_lt.symm]

theorem F.natEq (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => [decide (m i = n i)]) :=
  ((a.natLt c).branch (F.const a.src [false]) ((c.natLt a).branch
    (F.const a.src [false]) (F.const a.src [true]))).congr fun i => by
      rcases lt_trichotomy (m i) (n i) with h|h|h
      · simp [h,h.ne]
      · simp [h]
      · simp [h,h.ne',h.not_gt]

/-- Increment the quotient only while the next multiple is at most the
dividend. In particular division by zero gives zero as in Nat.div. -/
theorem F.quotient (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (m i / n i)) := by
  have size := a.dst.number.sub (fun j : Ix m => j.val.1)
  have t : F b x (fun i => un (min (m i) (m i / n i))) := by
    refine a.scan (s := fun i k => un (min k (m i / n i))) (F.const a.src (un 0))
      ((size.mono (fun j => (min_le_left _ _).trans j.property.le)).unary) ?_
    intro κ j k u _ g hk v
    have p := a.weaken j g
    have q := c.weaken j g
    have w := hk.add (F.const hk.src (un 1))
    apply (q.isEmpty.branch v ((p.natLt (w.mul q)).branch v w)).congr
    intro i
    by_cases e : n (j i) = 0
    · simp [e,un]
    have l := Nat.pos_of_ne_zero e
    have cond : (m (j i) < (k i+1)*n (j i)) ↔ ¬ (k i+1 ≤ m (j i) / n (j i)) := by
      rw [Nat.le_div_iff_mul_le l,not_le]
    simp only [un,List.isEmpty_replicate,decide_eq_true_eq,e,ite_false,cond]
    split <;> congr 1 <;> omega
  simpa only [min_eq_right (Nat.div_le_self _ _)] using t

theorem euclid_size (p : ℕ × ℕ) (k : ℕ) :
    (euclid^[k] p).1 + (euclid^[k] p).2 ≤ p.1+p.2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize euclid^[k] p = v at *
    unfold euclid
    split
    · exact ih
    · change v.2 % v.1 + v.1 ≤ _
      have e := Nat.mod_le v.2 v.1
      omega

theorem F.gcdNat (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (Nat.gcd (m i) (n i))) := by
  let P := fun i k => euclid^[k] (m i,n i)
  have size := (a.dst.number.add c.dst.number).sub (fun j : Ix m => j.val.1)
  have left : Small (subB b m) (fun j => (P j.val.1 j.val.2).1) :=
    size.mono fun j => (Nat.le_add_right _ _).trans (euclid_size _ _)
  have right : Small (subB b m) (fun j => (P j.val.1 j.val.2).2) :=
    size.mono fun j => (Nat.le_add_left _ _).trans (euclid_size _ _)
  have t : F b x (fun i => twoN (P i (m i))) := by
    refine a.scan (s := fun i k => twoN (P i k)) (a.pair c)
      (left.unary.duo right.unary) ?_
    intro κ j k u _ _ _ v
    have q := v.fst
    have p := v.snd
    have modP := p.minus (q.mul (p.quotient q))
    apply (q.isEmpty.branch v (modP.pair q)).congr
    intro i
    rw [show P (j i) (k i+1) = euclid (P (j i) (k i)) from Function.iterate_succ_apply' _ _ _]
    rw [euclid]
    simp only [un,List.isEmpty_replicate,decide_eq_true_eq]
    split <;> simp [twoN,un,Nat.mod_eq_sub_mul_div]
  exact t.snd.congr fun i => by
    rw [show (P i (m i)).2 = (m i).gcd (n i) from euclid_eq _ _ _ le_rfl]

theorem F.lcmNat (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (Nat.lcm (m i) (n i))) := by
  apply ((a.mul c).quotient (a.gcdNat c)).congr
  intro i
  by_cases e : (m i).gcd (n i) = 0
  · obtain ⟨h,g⟩ := Nat.gcd_eq_zero_iff.mp e
    simp [h,g]
  exact congrArg un (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero e)
    (by rw [Nat.mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm]))

theorem F.coprimeTotal (hm : F b x (fun i => un (m i))) :
    F b x (fun i => un (m i).totient) := by
  have size := hm.dst.number.sub (fun j : Ix m => j.val.1)
  have cap (j : Ix m) : coprimeCount (m j.val.1) j.val.2 ≤ m j.val.1 := by
    unfold coprimeCount
    exact (Finset.card_filter_le ..).trans ((Finset.card_range _).le.trans j.property.le)
  refine hm.scan (s := fun i k => un (coprimeCount (m i) k)) ?_
    (size.mono cap).unary ?_
  · simpa [coprimeCount] using (F.const hm.src (un 0))
  intro κ q j u _ he hj hy
  have hg := (hm.weaken q he).gcdNat hj
  have hc := hg.natEq (n := fun _ => 1) (F.const hg.src (un 1))
  apply (hc.branch (hy.add (n := fun _ => 1) (F.const hy.src (un 1))) hy).congr
  intro i
  simp only [coprimeStep,decide_eq_true_eq,apply_ite un]

#print axioms F.minus
#print axioms F.natLt
#print axioms F.natEq
#print axioms F.quotient
#print axioms euclid_size
#print axioms F.gcdNat
#print axioms F.lcmNat
#print axioms F.coprimeTotal
end FastLaw.TM
