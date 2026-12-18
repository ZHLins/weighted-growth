import PolySpace

namespace FastLaw.TM
open WG.Tape WG.Input
variable {ι κ : Type} {b t s : ι → ℕ} {x y z : ι → Bits}

/-- A single linear bound for the entire family. The majorant
is a parameter of the proof, not part of the machine input. -/
def Lin (b t : ι → ℕ) : Prop := ∃ k : ℕ, ∀ i, t i ≤ k*(b i+1)
def Sized (b : ι → ℕ) (x : ι → Bits) := Lin b (fun i => (x i).length)

theorem Lin.mono (h : Lin b t) (le : ∀ i, s i ≤ t i) : Lin b s := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun i => (le i).trans (e i)⟩
theorem Lin.sub (h : Lin b t) (f : κ → ι) :
    Lin (fun i => b (f i)) (fun i => t (f i)) := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun i => e (f i)⟩
theorem Lin.self (b : ι → ℕ) : Lin b b :=
  ⟨1,fun i => by simp⟩
theorem Lin.num (b : ι → ℕ) (n : ℕ) : Lin b (fun _ => n) :=
  ⟨n,fun i => by rw [Nat.mul_succ]; exact Nat.le_add_left _ _⟩
theorem Lin.add (h : Lin b t) (g : Lin b s) : Lin b (fun i => t i + s i) := by
  obtain ⟨k,e⟩ := h
  obtain ⟨l,d⟩ := g
  exact ⟨k+l,fun i => by rw [Nat.add_mul]; exact Nat.add_le_add (e i) (d i)⟩
theorem Lin.scale (h : Lin b t) (c : ℕ) : Lin b (fun i => c * t i) := by
  obtain ⟨k,e⟩ := h
  exact ⟨c*k,fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (e i)⟩
theorem Lin.rscale (h : Lin b t) (c : ℕ) : Lin b (fun i => t i * c) :=
  (h.scale c).mono (fun _ => (Nat.mul_comm _ _).le)
theorem Sized.sub (h : Sized b x) (f : κ → ι) :
    Sized (fun i => b (f i)) (fun i => x (f i)) := Lin.sub h f
theorem Sized.app (h : Sized b x) (g : Sized b y) : Sized b (fun i => x i ++ y i) :=
  (Lin.add h g).mono fun _ => (List.length_append ..).le
theorem Sized.pack (h : Sized b x) : Sized b (fun i => digits (x i)) :=
  ((Lin.scale h 2).add (Lin.num b 1)).mono fun _ => (digits_len _).le
theorem Sized.duo (h : Sized b x) (g : Sized b y) :
    Sized b (fun i => WG.Gen.duo (x i) (y i)) := h.pack.app g.pack
theorem Lin.unary (h : Lin b t) : Sized b (fun i => WG.Gen.un (t i)) :=
  h.mono (fun i => by simp [WG.Gen.un])
theorem Sized.number (h : Sized b (fun i => WG.Gen.un (t i))) : Lin b t := by
  simpa [Sized,WG.Gen.un] using h
theorem Sized.linear (h : Sized b x) (c : ℕ) : Lin b (fun i => c*((x i).length+1)) :=
  (Lin.add h (Lin.num b 1)).scale c

/-- A fixed stack program that preserves any common suffix. The suffix
length has coefficient one, so these programs can act on large stacks. -/
def Space (b : ι → ℕ) (x y : ι → Bits) : Prop :=
  ∃ (k : ℕ) (p : Op), ∀ (i : ι) (s : Bits),
    BRun (k*(b i+1)+s.length) p (init (x i++s)) (init (y i++s))

def V (b : ι → ℕ) (x y : ι → Bits) : Prop :=
  Sized b x ∧ Space b (fun i => digits (x i)) (fun i => digits (y i))

theorem Space.src (h : Space b x y) : Sized b x := by
  obtain ⟨k,p,r⟩ := h
  exact ⟨k,fun i => by simpa [init,put] using (r i []).src 0⟩
theorem Space.dst (h : Space b x y) : Sized b y := by
  obtain ⟨k,p,r⟩ := h
  exact ⟨k,fun i => by simpa [init,put] using (r i []).dst 0⟩

theorem Space.pass (p : Op) (a : Sized b x) (time : Lin b t)
    (h : ∀ i, Pass p (x i) (y i) (t i)) : Space b x y := by
  obtain ⟨k,e⟩ := Lin.add a time
  exact ⟨k,p,fun i v => Search.bounded_pass (h i) v (by specialize e i;dsimp only at e;omega)⟩

theorem Space.trans (h : Space b x y) (g : Space b y z) : Space b x z := by
  obtain ⟨k,p,r⟩ := h
  obtain ⟨l,q,u⟩ := g
  refine ⟨k+l,.seq p q,fun i v => ?_⟩
  rw [Nat.add_mul]
  exact .seq ((r i v).mono (by omega)) ((u i v).mono (by omega))

theorem Space.keep (h : Space b x y) (v : Sized b z) :
    Space b (fun i => x i ++ z i) (fun i => y i ++ z i) := by
  obtain ⟨k,p,r⟩ := h
  obtain ⟨l,e⟩ := v
  refine ⟨k+l,p,fun i s => ?_⟩
  rw [List.append_assoc,List.append_assoc,Nat.add_mul]
  exact (r i (z i++s)).mono (by rw [List.length_append]; specialize e i;dsimp only at e;omega)

theorem Space.drop (h : Sized b x) : Space b (fun i => digits (x i)) (fun _ => []) :=
  Space.pass dropWord h.pack ((Lin.scale h 4).add (Lin.num b 3)) (fun i => drop_ok (x i))

theorem V.src (h : V b x y) : Sized b x := h.1
theorem V.dst (h : V b x y) : Sized b y :=
  Lin.mono h.2.dst (fun i => by rw [digits_len]; omega)
theorem V.refl (h : Sized b x) : V b x x :=
  ⟨h,Space.pass .skip h.pack (Lin.num b 1) (fun _ => noChange _)⟩
theorem V.trans (h : V b x y) (g : V b y z) : V b x z := ⟨h.src,h.2.trans g.2⟩
theorem V.sub (h : V b x y) (j : κ → ι) :
    V (fun i => b (j i)) (fun i => x (j i)) (fun i => y (j i)) := by
  obtain ⟨l,k,p,r⟩ := h
  exact ⟨l.sub j,k,p,fun i => r (j i)⟩
theorem V.weaken (h : V b x y) (j : κ → ι) {u : κ → Bits}
    (a : V (fun i => b (j i)) u (fun i => x (j i))) :
    V (fun i => b (j i)) u (fun i => y (j i)) := a.trans (h.sub j)
theorem V.congr (h : V b x y) (e : ∀ i, y i = z i) : V b x z := by
  rw [← funext e]
  exact h
theorem V.const (h : Sized b x) (v : Bits) : V b x (fun _ => v) :=
  ⟨h,(Space.drop h).trans (Space.pass (pushAll 0 (digits v)) (Lin.num b 0)
    (Lin.num b (2*(digits v).length+1)) (fun _ => literal _))⟩

#print axioms Lin.scale
#print axioms Space.pass
#print axioms Space.trans
#print axioms Space.keep
#print axioms V.dst
#print axioms V.const
end FastLaw.TM
