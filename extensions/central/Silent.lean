import Central

namespace FastLaw.TM.Stable
noncomputable section
open Module
variable {a : ℕ} {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W)

/-- The leftmost letter acts first. -/
noncomputable def action (T : Fin a → Module.End ℚ V) : List (Fin a) → Module.End ℚ V
  | [] => LinearMap.id
  | i :: w => (action T w).comp (T i)

theorem action_append (u v : List (Fin a)) :
    action T (u ++ v) = (action T v).comp (action T u) := by
  induction u with
  | nil => rfl
  | cons i w ih => rw [List.cons_append,action,action,ih]; rfl

def silent (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W) : Submodule ℚ V :=
  ⨅ w : List (Fin a), LinearMap.ker (H.comp (action T w))

def cut (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W) (n : ℕ) : Submodule ℚ V :=
  ⨅ w : List (Fin a), ⨅ _ : w.length ≤ n, LinearMap.ker (H.comp (action T w))

theorem mem_silent {x : V} :
    x ∈ silent T H ↔ ∀ w, H (action T w x) = 0 := by
  simp only [silent, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

theorem mem_cut {x : V} {n : ℕ} :
    x ∈ cut T H n ↔ ∀ w, w.length ≤ n → H (action T w x) = 0 := by
  simp only [cut, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

theorem bound (n : ℕ) : silent T H ≤ cut T H n :=
  fun _ hx => (mem_cut T H).mpr (fun w _ => (mem_silent T H).mp hx w)

theorem descending {m n : ℕ} (mn : m ≤ n) : cut T H n ≤ cut T H m :=
  fun _ hx => (mem_cut T H).mpr (fun w hw => (mem_cut T H).mp hx w (hw.trans mn))

theorem cut_ker (n : ℕ) : cut T H n ≤ LinearMap.ker H := by
  intro x hx
  exact (mem_cut T H).mp hx [] (Nat.zero_le n)

theorem invariant (i : Fin a) {x : V} (hx : x ∈ silent T H) :
    T i x ∈ silent T H := by
  apply (mem_silent T H).mpr
  intro w
  exact (mem_silent T H).mp hx (i :: w)

theorem largest (U : Submodule ℚ V) (le : U ≤ LinearMap.ker H)
    (stable : ∀ i x, x ∈ U → T i x ∈ U) :
    U ≤ silent T H := by
  intro x hx
  apply (mem_silent T H).mpr
  intro w
  induction w generalizing x with
  | nil => exact le hx
  | cons i w ih => exact ih (stable i x hx)

theorem stopped {n : ℕ} (h : cut T H n = cut T H (n+1)) :
    silent T H = cut T H n := by
  refine le_antisymm (bound T H n) (largest T H _ (cut_ker T H n) ?_)
  intro i x hx
  rw [h] at hx
  apply (mem_cut T H).mpr
  intro w hw
  exact (mem_cut T H).mp hx (i :: w) (Nat.succ_le_succ hw)

theorem silent_ker : silent T H ≤ LinearMap.ker H :=
  (bound T H 0).trans (cut_ker T H 0)

def descend (i : Fin a) : Module.End ℚ (V ⧸ silent T H) :=
  (silent T H).mapQ (silent T H) (T i) (fun _ hx => invariant T H i hx)

theorem induced (w : List (Fin a)) (x : V) :
    action (descend T H) w ((silent T H).mkQ x) =
      (silent T H).mkQ (action T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (T i x)

theorem output {u v : List (Fin a)}
    (h : action (descend T H) u = action (descend T H) v) (x : V) :
    H (action T u x) = H (action T v x) := by
  have e := LinearMap.congr_fun h ((silent T H).mkQ x)
  rw [induced, induced, ← sub_eq_zero, ← map_sub] at e
  have zero := silent_ker T H ((Submodule.Quotient.mk_eq_zero _).mp e)
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at zero

variable [FiniteDimensional ℚ V]

theorem first_stop :
    ∃ n ≤ finrank ℚ V, cut T H n = cut T H (n+1) := by
  by_contra! h
  have count (m : ℕ) (hm : m ≤ finrank ℚ V + 1) :
      finrank ℚ (cut T H m) + m ≤ finrank ℚ V := by
    induction m with
    | zero => exact Submodule.finrank_le _
    | succ m ih =>
      have strict := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (descending T H (Nat.le_succ m)) (h m (by omega)).symm)
      change finrank ℚ (cut T H (m+1)) < finrank ℚ (cut T H m) at strict
      have old := ih (by omega)
      omega
  have bad := count _ le_rfl
  omega

theorem finite : silent T H = cut T H (finrank ℚ V) := by
  obtain ⟨n,le,e⟩ := first_stop T H
  exact le_antisymm (bound T H _) ((descending T H le).trans (stopped T H e).ge)

theorem same_state {x y : V} :
    x - y ∈ silent T H ↔
      ∀ w, w.length ≤ finrank ℚ V → H (action T w x) = H (action T w y) := by
  rw [finite,mem_cut]
  simp only [map_sub,sub_eq_zero]

omit [FiniteDimensional ℚ V] in
theorem equal_output {u v : List (Fin a)} (h : action T u = action T v) (x : V) :
    H (action T u x) = H (action T v x) := by rw [h]

#print axioms induced
#print axioms output
#print axioms action_append
#print axioms invariant
#print axioms largest
#print axioms stopped
#print axioms first_stop
#print axioms finite
#print axioms same_state
#print axioms equal_output
end
end FastLaw.TM.Stable
