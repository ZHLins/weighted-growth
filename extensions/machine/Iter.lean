import Loop
import Pairing

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen
variable {ι κ : Type} {b n m : ι → ℕ} {x y : ι → Bits}
abbrev Env (x : ι → Bits) (s : ι → ℕ → Bits) (i : ι) (k : ℕ) : Bits :=
  duo (x i) (duo (un k) (s i k))

theorem F.weaken (h : F b x y) (j : κ → ι) {u : κ → Bits}
    (a : F (fun i => b (j i)) u (fun i => x (j i))) :
    F (fun i => b (j i)) u (fun i => y (j i)) := a.trans (h.sub j)

theorem F.iter {s : ι → ℕ → Bits} (cn : F b x (fun i => un (n i)))
    (c0 : F b x (fun i => s i 0))
    (cs : F (subB b n) (fun a => Env x s a.val.1 a.val.2)
      (fun a => s a.val.1 (a.val.2+1))) :
    F b x (fun i => s i (n i)) := by
  have init : F b x (fun i => Env x s i 0) :=
    (F.refl cn.src).pair ((F.const cn.src (un 0)).pair c0)
  have env := F.refl cs.src
  have adv : F (subB b n) (fun a => Env x s a.val.1 a.val.2)
      (fun a => Env x s a.val.1 (a.val.2+1)) := by
    apply (env.fst.pair (((F.const cs.src [true]).append env.snd.fst).pair cs)).congr
    intro a
    simp [Env,un,List.replicate_succ]
  have e : F b x (fun i => Env x s i (n i)) :=
    ⟨cn.src,(cn.both init).trans (run_cycle (v:=Env x s) cn.dst.number adv)⟩
  exact e.snd.snd

theorem F.scan {s : ι → ℕ → Bits} (cn : F b x (fun i => un (n i)))
    (c0 : F b x (fun i => s i 0))
    (size : Fits (subB b n) (fun a => s a.val.1 a.val.2))
    (cs : ∀ {κ : Type} (j : κ → ι) (k : κ → ℕ) {u : κ → Bits},
      (∀ i, k i < n (j i)) →
      F (fun i => b (j i)) u (fun i => x (j i)) →
      F (fun i => b (j i)) u (fun i => un (k i)) →
      F (fun i => b (j i)) u (fun i => s (j i) (k i)) →
      F (fun i => b (j i)) u (fun i => s (j i) (k i+1))) :
    F b x (fun i => s i (n i)) := by
  have h : Fits (subB b n) (fun a => un a.val.2) :=
    ((cn.dst.number.sub (fun a : Ix n => a.val.1)).mono
      (s:=fun a => a.val.2) (fun a => a.property.le)).unary
  have e := F.refl ((cn.src.sub (fun a : Ix n => a.val.1)).duo (h.duo size))
  refine cn.iter (s:=s) c0 ?_
  exact cs (κ:=Ix n) (fun a => a.val.1) (fun a => a.val.2)
    (fun a => a.property) e.fst e.snd.fst e.snd.snd

theorem F.add (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (m i+n i)) := (a.append c).congr fun _ => by simp [un]

theorem F.mul (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i))) :
    F b x (fun i => un (m i*n i)) := by
  have size := (a.dst.number.mul c.dst.number).sub (fun j : Ix n => j.val.1)
  refine c.scan (s:=fun i k => un (m i*k))
    (by simpa using F.const c.src (un 0))
    ((size.mono (fun j => Nat.mul_le_mul_left _ j.property.le)).unary) ?_
  intro κ j k u _ q _ v
  simpa only [Nat.mul_succ] using v.add (a.weaken j q)

theorem F.pow (a : F b x (fun i => un (m i))) (c : F b x (fun i => un (n i)))
    (sz : Small b (fun i => m i ^ n i)) :
    F b x (fun i => un (m i^n i)) := by
  have size := (sz.add (Small.num b 1)).sub (fun j : Ix n => j.val.1)
  refine c.scan (s:=fun i k => un (m i^k)) (by simpa using F.const c.src (un 1)) ?_ ?_
  · refine Small.unary (size.mono ?_)
    intro j
    by_cases h : m j.val.1 = 0
    · rw [h]
      cases j.val.2 <;> simp
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) j.property.le).trans (Nat.le_succ _)
  intro κ j k u _ q _ v
  simpa only [pow_succ] using v.mul (a.weaken j q)

#print axioms F.iter
#print axioms F.scan
#print axioms F.mul
#print axioms F.pow
end FastLaw.TM
