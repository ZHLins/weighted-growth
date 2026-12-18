import BinaryCore
import SquareFree

namespace InfiniteGrowth
variable (K : Type) [Field K]

theorem binary_code_inj {u v : List (Fin 4)} (hu : Good u) (hv : Good v)
    (e : ((code u).map (binary K)).prod = ((code v).map (binary K)).prod) : u = v := by
  apply local_word_inj K hu hv
  apply LinearMap.ext
  intro x
  have p := code_root K u (x,0)
  rw [e,code_root] at p
  exact p.symm

/-- The four-letter growth estimate transfers to two bits per letter. -/
theorem binary_many (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset (List (Fin 2)), 2^(n/2) ≤ S.card ∧
      (∀ w ∈ S, w ≠ [] ∧ w.length ≤ n) ∧
      (∀ u ∈ S, ∀ v ∈ S, (u.map (binary K)).prod = (v.map (binary K)).prod → u = v) := by
  obtain ⟨R,size,good⟩ := many (n/2)
  have inj : Set.InjOn code ↑R := by
    intro u hu v hv e
    exact binary_code_inj K (good _ hu).2 (good _ hv).2 (by rw [e])
  refine ⟨R.image code,by rw [Finset.card_image_of_injOn inj]; exact size,?_,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    rw [← List.length_pos_iff,code_length,(good _ hu).1]
    omega
  · intro w hw z hz e
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact congrArg code (binary_code_inj K (good _ hu).2 (good _ hv).2 e)

#check binary_fifth
#check binary_local
#check binary_many
#print axioms binary_code_inj
#print axioms binary_many
end InfiniteGrowth
