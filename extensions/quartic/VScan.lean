import VPair
namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen

/-- A unary loop spends space for a single counter, the current state
and one step, independently of how many times the step runs. -/
theorem BRun.cycle_loop (p : Op) (v : ℕ → Bits) (n T j r : ℕ) (e : j+r=n)
    (t : Bits) (sz : (digits (v j)).length ≤ T)
    (step : ∀ k < n, BRun (T+t.length) p (init (digits (v k) ++ t))
      (init (digits (v (k+1)) ++ t))) :
    BRun (T+11*n+6+t.length) (.loop 0 (cycleBody p))
      (init (digits (un r) ++ (digits (v j) ++ t)))
      (init (false :: (digits (v n) ++ t))) := by
  induction r generalizing j with
  | zero =>
    rw [Nat.add_zero] at e
    subst j
    exact .stop rfl (Caps.init (by simp only [List.length_append,digits_len,
      un,List.replicate_zero,List.length_nil] at *; omega))
  | succ r ih =>
    have st := step j (by omega)
    have sz' : (digits (v (j+1))).length + t.length ≤ T+t.length := by
      rw [← List.length_append]
      exact st.dst 0
    have one := st.dipWord (un r)
    have a : Caps (T+11*n+6+t.length) (init
        (true :: true :: (digits (un r) ++ (digits (v j) ++ t)))) := by
      apply Caps.init
      simp only [List.length_cons,List.length_append,digits_len,un,List.length_replicate] at *
      omega
    have ab := (BRun.cut a).seq ((BRun.cut (BRun.cut a).dst).seq (one.mono
      (K:=T+11*n+6+t.length) (by rw [show (un r).length=r by simp [un]];omega)))
    exact .more rfl ab (ih (j+1) (by omega) (by omega))

variable {ι κ : Type} {b n m : ι → ℕ} {x y : ι → Bits}

theorem Space.run_cycle {v : ι → ℕ → Bits} (hn : Lin b n)
    (start : Sized b (fun i => v i 0))
    (step : V (subB b n) (fun j => v j.val.1 j.val.2)
      (fun j => v j.val.1 (j.val.2+1))) :
    Space b (fun i => digits (un (n i)) ++ digits (v i 0)) (fun i => digits (v i (n i))) := by
  obtain ⟨_,k,p,h⟩ := step
  obtain ⟨l,e⟩ := start.pack
  obtain ⟨m,r⟩ := (hn.scale 11).add (Lin.num b 6)
  refine ⟨k+l+m,cycle p,fun i t => ?_⟩
  have z : (digits (v i 0)).length ≤ (k+l)*(b i+1) :=
    (e i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have u := BRun.cycle_loop p (v i) (n i) ((k+l)*(b i+1)) 0 (n i) (Nat.zero_add _) t z
    (fun j hj => (h ⟨(i,j),hj⟩ t).mono (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_add_right k l)) _))
  rw [List.append_assoc,Nat.add_mul]
  specialize r i
  dsimp only at r
  exact (u.seq (BRun.cut u.dst)).mono (by omega)

theorem V.iter {s : ι → ℕ → Bits} (cn : V b x (fun i => un (n i)))
    (c0 : V b x (fun i => s i 0))
    (cs : V (subB b n) (fun a => Env x s a.val.1 a.val.2)
      (fun a => s a.val.1 (a.val.2+1))) :
    V b x (fun i => s i (n i)) := by
  have init : V b x (fun i => Env x s i 0) :=
    (V.refl cn.src).pair ((V.const cn.src (un 0)).pair c0)
  have env := V.refl cs.src
  have adv : V (subB b n) (fun a => Env x s a.val.1 a.val.2)
      (fun a => Env x s a.val.1 (a.val.2+1)) := by
    apply (env.fst.pair (((V.const cs.src [true]).append env.snd.fst).pair cs)).congr
    intro a
    simp [Env,un,List.replicate_succ]
  have e : V b x (fun i => Env x s i (n i)) :=
    ⟨cn.src,(cn.both init).trans (Space.run_cycle (v:=Env x s) cn.dst.number init.dst adv)⟩
  exact e.snd.snd

theorem V.scan {s : ι → ℕ → Bits} (cn : V b x (fun i => un (n i)))
    (c0 : V b x (fun i => s i 0))
    (size : Sized (subB b n) (fun a => s a.val.1 a.val.2))
    (cs : ∀ {κ : Type} (j : κ → ι) (k : κ → ℕ) {u : κ → Bits},
      (∀ i, k i < n (j i)) →
      V (fun i => b (j i)) u (fun i => x (j i)) →
      V (fun i => b (j i)) u (fun i => un (k i)) →
      V (fun i => b (j i)) u (fun i => s (j i) (k i)) →
      V (fun i => b (j i)) u (fun i => s (j i) (k i+1))) :
    V b x (fun i => s i (n i)) := by
  have h : Sized (subB b n) (fun a => un a.val.2) :=
    ((cn.dst.number.sub (fun a : Ix n => a.val.1)).mono
      (s:=fun a => a.val.2) (fun a => a.property.le)).unary
  have e := V.refl ((cn.src.sub (fun a : Ix n => a.val.1)).duo (h.duo size))
  refine cn.iter (s:=s) c0 ?_
  exact cs (κ:=Ix n) (fun a => a.val.1) (fun a => a.val.2)
    (fun a => a.property) e.fst e.snd.fst e.snd.snd

theorem V.add (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    V b x (fun i => un (m i+n i)) := (a.append c).congr fun _ => by simp [un]

theorem V.mul (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i))) :
    Lin b (fun i => m i*n i) → V b x (fun i => un (m i*n i)) := by
  intro sz
  have size := sz.sub (fun j : Ix n => j.val.1)
  refine c.scan (s:=fun i k => un (m i*k))
    (by simpa using V.const c.src (un 0))
    ((size.mono (fun j => Nat.mul_le_mul_left _ j.property.le)).unary) ?_
  intro κ j k u _ q _ v
  simpa only [Nat.mul_succ] using v.add (a.weaken j q)

theorem V.pow (a : V b x (fun i => un (m i))) (c : V b x (fun i => un (n i)))
    (sz : Lin b (fun i => m i ^ n i)) :
    V b x (fun i => un (m i^n i)) := by
  have size := (sz.add (Lin.num b 1)).sub (fun j : Ix n => j.val.1)
  refine c.scan (s:=fun i k => un (m i^k)) (by simpa using V.const c.src (un 1)) ?_ ?_
  · refine Lin.unary (size.mono ?_)
    intro j
    by_cases h : m j.val.1 = 0
    · rw [h]
      cases j.val.2 <;> simp
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) j.property.le).trans (Nat.le_succ _)
  intro κ j k u lt q _ v
  have lim : Lin (fun i => b (j i)) (fun i => m (j i) ^ k i * m (j i)) := by
    refine (sz.sub j).mono (fun i => ?_)
    rw [← pow_succ]
    by_cases h : m (j i) = 0
    · simp [h]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (lt i)
  simpa only [pow_succ] using v.mul (a.weaken j q) lim

#print axioms BRun.cycle_loop
#print axioms Space.run_cycle
#print axioms V.iter
#print axioms V.scan
#print axioms V.mul
#print axioms V.pow
end FastLaw.TM
