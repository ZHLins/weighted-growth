import Unary
import Control
namespace FastLaw.TM
open WG.Gen WG.Tape WG.Input
variable {ι : Type} {b n d : ι → ℕ} {x u v : ι → Bits}

theorem window_le (d j : ℕ) : lcmWindow d j ≤ B d := by
  apply Nat.le_of_dvd (Bpos d)
  apply Finset.lcm_dvd
  intro k hk
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hk
  exact B_dvd (Finset.mem_Icc.mp mem).1 le

theorem F.period (dim : F b x (fun i => un (d i))) (size : Small b (fun i => B (d i))) :
    F b x (fun i => un (B (d i))) := by
  have top := (F.const dim.src (un 2)).mul (m:=fun _ => 2) dim
  refine top.scan (s:=fun i k => un (lcmWindow (d i) k)) ?_ ?_ ?_
  · simpa [lcmWindow] using (F.const dim.src (un 1))
  · exact ((size.sub (fun a : Ix (fun i => 2*d i) => a.val.1)).mono
      (fun a => window_le _ a.val.2)).unary
  intro κ j k e _ orig cnt val
  have next := cnt.add (n:=fun _ => 1) (F.const cnt.src (un 1))
  have branch := (dim.weaken j orig).natLt next.coprimeTotal
  apply (branch.branch val (next.lcmNat val)).congr
  intro i
  simp only [windowStep,decide_eq_true_eq,apply_ite un]

theorem F.wordPow (a : F b x u) (h : F b x (fun i => un (n i))) :
    F b x (fun i => WG.Law.pow (· ++ ·) (u i) (n i)) := by
  refine h.scan (s:=fun i k => WG.Law.pow (· ++ ·) (u i) k) a ?_ ?_
  · have size := ((h.dst.number.add (Small.num b 1)).mul a.dst).sub
      (fun i : Ix n => i.val.1)
    refine size.mono ?_
    intro i
    rw [WG.Uniform.powerLength]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ i.property.le)
  intro κ j _ e _ orig _ p
  exact p.append (a.weaken j orig)

theorem prepare_last (a c : Bits) (k : ℕ) :
    prepare (· ++ ·) (k+1) a c =
      let r := prepare (· ++ ·) k a c
      (r.1 ++ ((r.1 ++ r.2) ++ r.1), ((r.1 ++ r.2) ++ r.1) ++ r.1) := by
  induction k generalizing a c with
  | zero => rfl
  | succ k ih =>
    rw [prepare_next]
    exact ih _ _

theorem F.prepared (dim : F b x (fun i => un (d i)))
    (size : Small b (fun i => 4^(d i))) :
    F b x (fun i => words (prepare (· ++ ·) (d i) [false] [true])) := by
  let q := fun k => prepare (· ++ ·) k [false] [true]
  refine dim.scan (s:=fun _ k => words (q k)) (F.const dim.src (duo [false] [true])) ?_ ?_
  · have left : Fits (subB b d) (fun a => (q a.val.2).1) := by
      refine (size.sub (fun a : Ix d => a.val.1)).mono ?_
      intro a
      rw [show (q a.val.2).1.length = 4^a.val.2 by
        simpa using prepare_length (x:=[false]) (y:=[true]) a.val.2 rfl]
      exact Nat.pow_le_pow_right (by decide) a.property.le
    have right : Fits (subB b d) (fun a => (q a.val.2).2) := by
      refine Small.mono left ?_
      intro a
      exact (prepare_apart a.val.2 (x:=[false]) (y:=[true]) (by simp [WG.Law.Apart])).1.ge
    exact left.duo right
  intro κ j k e _ _ _ p
  have t := (p.fst.append p.snd).append p.fst
  simp only [q,prepare_last]
  exact (p.fst.append t).pair (t.append p.fst)

theorem F.swapped (a : F b x u) (c : F b x v) (h : F b x (fun i => un (d i)))
    (size : Small b (fun i => 2^(d i))) :
    F b x (fun i => words (WG.Law.swaps (· ++ ·) (d i) (u i) (v i))) := by
  refine h.scan (s:=fun i k => words (WG.Law.swaps (· ++ ·) k (u i) (v i))) (a.pair c) ?_ ?_
  · have both (i : ι) (k : ℕ) :
        let q := WG.Law.swaps (· ++ ·) k (u i) (v i)
        q.1.length + q.2.length = 2^k*((u i).length+(v i).length) := by
      induction k with
      | zero => simp [WG.Law.swaps]
      | succ k ih =>
        simp only [swaps_last,List.length_append,pow_succ] at *
        linarith
    have tot := (size.mul (Small.add a.dst c.dst)).sub (fun a : Ix d => a.val.1)
    refine Small.mono (((Small.num _ 2).mul tot).add (Small.num _ 2)) ?_
    intro z
    simp only [words,duo,List.length_append,digits_len]
    have eq := both z.val.1 z.val.2
    dsimp only at eq
    have le := Nat.mul_le_mul_right ((u z.val.1).length+(v z.val.1).length)
      (Nat.pow_le_pow_right (n:=2) (by decide) z.property.le)
    omega
  intro κ j k e _ _ _ p
  simp only [swaps_last]
  exact (p.fst.append p.snd).pair (p.snd.append p.fst)

namespace Case
theorem dim : F credit unary (fun i => un i.d) := (F.refl fits_unary).fst
theorem period : F credit unary (fun i => un (B i.d)) := dim.period small_B
theorem two : Small credit (fun i => 2^i.d) :=
  (small_exp 1).mono (fun i => Nat.pow_le_pow_right (by decide) (by simpa using le_cube i))
theorem four : Small credit (fun i => 4^i.d) := by
  refine (two.pow 2).mono (fun i => le_of_eq ?_)
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_mul,Nat.mul_comm]
theorem length : F credit unary (fun i => un (L i.d)) :=
  (((F.const fits_unary (un 4)).pow (m:=fun _ => 4) dim four).mul period).mul
    ((F.const fits_unary (un 2)).pow (m:=fun _ => 2) dim two)
theorem degree : F credit unary (fun i => un (Hom.degree i.d)) :=
  (F.const fits_unary (un 3)).mul (m:=fun _ => 3)
    (length.quotient (n:=fun _ => 4) (F.const fits_unary (un 4)))
theorem law : F credit unary (fun i => words (pair i.d)) := by
  have p := dim.prepared four
  have q := period.minus (n:=fun _ => 1) (F.const fits_unary (un 1))
  exact (p.fst.wordPow q).swapped (p.snd.wordPow q) dim two
#print axioms period
#print axioms length
#print axioms degree
#print axioms law
end Case
end FastLaw.TM
