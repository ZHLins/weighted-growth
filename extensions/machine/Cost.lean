import TotalC
namespace FastLaw.TM
open WG.Tape WG.Input
variable {ι κ : Type} {b t s : ι → ℕ} {x y z : ι → Bits}

/-- A common exponent for the entire input family. The majorant b is
only a parameter in the proof. It is never passed to the machine. -/
def Small (b t : ι → ℕ) : Prop := ∃ k : ℕ, ∀ i, t i ≤ (b i+2)^k
def Fits (b : ι → ℕ) (x : ι → Bits) := Small b (fun i => (x i).length)

theorem Small.mono (h : Small b t) (le : ∀ i, s i ≤ t i) : Small b s := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun i => (le i).trans (e i)⟩
theorem Small.sub (h : Small b t) (f : κ → ι) :
    Small (fun i => b (f i)) (fun i => t (f i)) := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun i => e (f i)⟩
theorem Small.self (b : ι → ℕ) : Small b b :=
  ⟨1,fun i => by simp⟩
theorem Small.num (b : ι → ℕ) (n : ℕ) : Small b (fun _ => n) :=
  ⟨n,fun i => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) _)⟩
theorem Small.add (h : Small b t) (g : Small b s) : Small b (fun i => t i + s i) := by
  obtain ⟨k,e⟩ := h
  obtain ⟨l,d⟩ := g
  refine ⟨max k l + 1,fun i => ?_⟩
  have u : t i ≤ (b i+2)^(max k l) := (e i).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have v : s i ≤ (b i+2)^(max k l) := (d i).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; gcongr; omega)
theorem Small.mul (h : Small b t) (g : Small b s) : Small b (fun i => t i * s i) := by
  obtain ⟨k,e⟩ := h
  obtain ⟨l,d⟩ := g
  exact ⟨k+l,fun i => by rw [pow_add]; exact Nat.mul_le_mul (e i) (d i)⟩
theorem Small.pow (h : Small b t) (n : ℕ) : Small b (fun i => t i ^ n) := by
  obtain ⟨k,e⟩ := h
  exact ⟨k*n,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (e i) n⟩
theorem Small.app (h : Fits b x) (g : Fits b y) : Fits b (fun i => x i ++ y i) := by
  unfold Fits at *
  exact (h.add g).mono fun i => (List.length_append ..).le
theorem Fits.sub (h : Fits b x) (f : κ → ι) :
    Fits (fun i => b (f i)) (fun i => x (f i)) := Small.sub h f
theorem Fits.app (h : Fits b x) (g : Fits b y) : Fits b (fun i => x i ++ y i) :=
  Small.app h g
theorem Fits.pack (h : Fits b x) : Fits b (fun i => digits (x i)) :=
  (((Small.num b 2).mul h).add (Small.num b 1)).mono fun _ => (digits_len _).le
theorem Fits.duo (h : Fits b x) (g : Fits b y) :
    Fits b (fun i => WG.Gen.duo (x i) (y i)) := h.pack.app g.pack
theorem Small.unary (h : Small b t) : Fits b (fun i => WG.Gen.un (t i)) :=
  h.mono (fun i => by simp [WG.Gen.un])
theorem Fits.number (h : Fits b (fun i => WG.Gen.un (t i))) : Small b t := by
  simpa [Fits,WG.Gen.un] using h

theorem cells {p : Op} {a c : Store} {n : ℕ} (r : Runs p a c n) (i : ℕ) :
    (c i).length ≤ (a i).length + n := by
  induction r with
  | skip => omega
  | push s j v => by_cases e : i=j <;> simp [put,e]
  | pop s j => by_cases e : i=j <;> simp [put,e]; omega
  | seq _ _ f g => omega
  | yes _ _ f => omega
  | no _ _ f => omega
  | stop => omega
  | more _ _ _ f g => omega
  | le _ _ f => omega

def Raw (b : ι → ℕ) (x y : ι → Bits) : Prop :=
  ∃ (p : Op) (t : ι → ℕ), Small b t ∧ ∀ i, Pass p (x i) (y i) (t i)

def F (b : ι → ℕ) (x y : ι → Bits) : Prop :=
  Fits b x ∧ Raw b (fun i => digits (x i)) (fun i => digits (y i))

theorem F.src (h : F b x y) : Fits b x := h.1

theorem F.dst (h : F b x y) : Fits b y := by
  obtain ⟨l,p,t,k,r⟩ := h
  refine (Small.add l k).mono fun i => ?_
  have h := cells (r i []) 0
  simp only [List.append_nil,init,put,Function.update_self,digits_len] at h
  omega

theorem Raw.trans (h : Raw b x y) (g : Raw b y z) : Raw b x z := by
  obtain ⟨p,t,a,r⟩ := h
  obtain ⟨q,s,k,u⟩ := g
  exact ⟨.seq p q,_,(a.add k).add (Small.num b 1),fun i => (r i).thenDo (u i)⟩

theorem F.refl (h : Fits b x) : F b x x :=
  ⟨h,.skip,_,Small.num b 1,fun _ => noChange _⟩
theorem F.trans (h : F b x y) (g : F b y z) : F b x z := ⟨h.src,h.2.trans g.2⟩
theorem F.sub (h : F b x y) (j : κ → ι) :
    F (fun i => b (j i)) (fun i => x (j i)) (fun i => y (j i)) := by
  obtain ⟨l,p,t,k,r⟩ := h
  exact ⟨l.sub j,p,_,k.sub j,fun i => r (j i)⟩
theorem F.congr (h : F b x y) (e : ∀ i, y i = z i) : F b x z := by
  rw [← funext e]
  exact h
theorem F.const (h : Fits b x) (v : Bits) : F b x (fun _ => v) :=
  ⟨h,.seq dropWord (pushAll 0 (digits v)),_,
    ((((Small.num b 4).mul h).add (Small.num b 3)).add
      (Small.num b (2*(digits v).length+1))).add (Small.num b 1),
    fun i => (drop_ok (x i)).thenDo (literal _)⟩

#print axioms F.dst
#print axioms F.const
end FastLaw.TM
