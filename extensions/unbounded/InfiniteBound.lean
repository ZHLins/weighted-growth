import LocalAction
import SquareFree

namespace InfiniteGrowth

open WG.Public WG.Journal

variable {s : ℕ}

/-- A finite family of distinct positive products counts towards the ball,
without any assumption on the dimension of a representation. -/
theorem word_bound {M : Type} [Monoid M] (A : Fin s → M) {n : ℕ}
    (S : Finset (List (Fin s))) (len : ∀ w ∈ S, w ≠ [] ∧ w.length ≤ n)
    (inj : ∀ u ∈ S, ∀ v ∈ S, (u.map A).prod = (v.map A).prod → u = v) :
    S.card ≤ (ball A n).ncard := by
  have fin : (ball A n).Finite := by
    rw [ballEq]
    exact WG.MathBridge.ordBall_finite _ _ _
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn (fun w => (w.map A).prod)
    (fun w hw => ⟨w, (len w hw).1, (len w hw).2, rfl⟩)
    (fun u hu v hv => inj u hu v hv) fin

theorem law_excludes_free {M : Type} [Monoid M] {A : Fin s → M}
    (h : Law A) : ¬ Free A := by
  obtain ⟨u,v,hu,hv,ne,eq⟩ := h
  rintro ⟨p,hp,inj⟩
  exact ne (inj u v hu hv (eq p hp))

/-- A common zero power on the positive words supplies the law x^k = y^k
on the entire semigroup they generate. -/
theorem power_law {M : Type} [MonoidWithZero M] (A : Fin s → M) {k : ℕ}
    (hk : 0 < k) (hp : ∀ w : List (Fin s), w ≠ [] → (w.map A).prod ^ k = 0) :
    Law A ∧ ¬ Free A := by
  have zero {x : M} (hx : x ∈ Subsemigroup.closure (Set.range A)) : x^k = 0 := by
    obtain ⟨w,hw,eq⟩ := (generated A x).mpr hx
    rw [WG.Public.eval A w hw] at eq
    rw [← Option.some.inj eq]
    exact hp w hw
  have law : Law A := by
    refine ⟨List.replicate k false, List.replicate k true, ?_, ?_, ?_, ?_⟩
    · simp [hk.ne']
    · simp [hk.ne']
    · cases k with
      | zero => contradiction
      | succ k => simp [List.replicate_succ]
    · intro p mem
      simp only [List.map_replicate, List.prod_replicate, zero (mem false), zero (mem true)]
  exact ⟨law, law_excludes_free law⟩

/-- The floor in the binary block estimate costs at most a factor of three
in the exponent for n ≥ 2. In particular the journal growth test fails. -/
theorem not_weak {g : ℕ → ℕ} (h : ∀ n, 2 ≤ n → 2^(n/2) ≤ g n) : ¬ Weak g := by
  intro slow
  refine slow ⟨5/4, by norm_num, Filter.eventually_atTop.mpr ⟨2, ?_⟩⟩
  intro n hn
  calc
    (5/4 : ℝ)^n ≤ (5/4 : ℝ)^(3*(n/2)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((5/4 : ℝ)^3)^(n/2) := pow_mul _ _ _
    _ ≤ (2:ℝ)^(n/2) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ (g n : ℝ) := by exact_mod_cast h n hn

variable (K : Type) [Field K]

theorem infinite_space : ¬ FiniteDimensional K (Space K) := by
  change ¬ Module.Finite K (List (Fin 4) →₀ K)
  rw [Module.finite_finsupp_self_iff]
  exact not_or.mpr ⟨not_subsingleton K, fun _ => not_finite (List (Fin 4))⟩

theorem local_growth (n : ℕ) (hn : 0 < n) :
    2^n ≤ (ball (localFamily K) n).ncard := by
  obtain ⟨S,hl,hs⟩ := many n
  apply hl.trans
  apply word_bound _ S
  · intro w hw
    obtain ⟨len,_⟩ := hs w hw
    exact ⟨by rintro rfl; simp at len; omega, len.le⟩
  · exact fun u hu v hv => local_word_inj K (hs u hu).2 (hs v hv).2

/-- Four operators on a countably based space over every field. Every
vector is killed by all sufficiently long products, and every positive
word squares to zero, yet the positive-product balls grow exponentially. -/
theorem counterexample :
    ¬ FiniteDimensional K (Space K) ∧
    (∀ x : Space K, ∃ N : ℕ, ∀ w : List (Fin 4), N ≤ w.length →
      (w.map (localFamily K)).prod x = 0) ∧
    (∀ w : List (Fin 4), w ≠ [] → (w.map (localFamily K)).prod ^ 2 = 0) ∧
    Law (localFamily K) ∧ ¬ Free (localFamily K) ∧
    (∀ n : ℕ, 0 < n → 2^n ≤ (ball (localFamily K) n).ncard) ∧
    ¬ Weak (fun n => (ball (localFamily K) n).ncard) ∧
    ¬ Roots (fun n => (ball (localFamily K) n).ncard) := by
  obtain ⟨law,nf⟩ := power_law (localFamily K) (by decide : 0 < 2) (local_word_square K)
  have fast : ¬ Weak (fun n => (ball (localFamily K) n).ncard) := by
    apply not_weak
    exact fun n hn => le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self n 2))
      (local_growth K n (by omega))
  exact ⟨infinite_space K, locally_zero K, local_word_square K, law, nf,
    local_growth K, fast, fun h => fast (roots_weak h)⟩

#check counterexample
#print axioms word_bound
#print axioms law_excludes_free
#print axioms power_law
#print axioms not_weak
#print axioms infinite_space
#print axioms local_growth
#print axioms counterexample

end InfiniteGrowth
