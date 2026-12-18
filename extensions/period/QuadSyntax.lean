import QuadStable

namespace FastLaw
open WG.Law

/-- Each output retains its second block, which separates the two words. -/
theorem prepare_apart (n : ℕ) {x y : List Bool} (h : Apart x y) :
    Apart (prepare (· ++ ·) n x y).1 (prepare (· ++ ·) n x y).2 := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨len,ne,hx,_⟩ := h
    have p : Apart (x++x) (x++y) :=
      ⟨by simp [len],by simp [ne],by simp [hx],by simp [hx]⟩
    have b := apartAppend (u:=y++x) (v:=x++x) p (by simp [len])
    rw [prepare_next]
    apply ih
    simpa only [List.append_assoc] using b

theorem prepare_length (n : ℕ) {x y : List Bool} (h : x.length = y.length) :
    (prepare (· ++ ·) n x y).1.length = 4^n*x.length := by
  induction n generalizing x y with
  | zero => change x.length = 4^0*x.length; simp
  | succ n ih =>
    rw [prepare_next,ih (by simp [h])]
    simp only [List.length_append,h]
    ring

theorem pairInfo (d k : ℕ) :
    let b := pairLaw (· ++ ·) d k [false] [true]
    b.1 ≠ [] ∧ b.2 ≠ [] ∧ b.1 ≠ b.2 ∧
      b.1.length = 4^d*(k+1)*2^d ∧ b.2.length = 4^d*(k+1)*2^d := by
  let p := prepare (· ++ ·) d [false] [true]
  have h : Apart p.1 p.2 := prepare_apart d (by simp [Apart])
  have len : p.1.length = 4^d := by
    simpa using prepare_length (x:=[false]) (y:=[true]) d rfl
  have u := apartPow h k
  have both := apartSwaps d _ _ u
  have sizes := WG.Uniform.swapLength _ _ u.1 d
  rw [WG.Uniform.powerLength,len,show 2^d*((k+1)*4^d) = 4^d*(k+1)*2^d by ring] at sizes
  exact ⟨both.2.2.1,both.2.2.2,both.2.1,sizes⟩

variable {M : Type*} {m : M → M → M}

theorem evalPrepare (ev : List Bool → M)
    (hm : ∀ x y : List Bool, ev (x++y) = m (ev x) (ev y))
    (n : ℕ) (x y : List Bool) :
    Prod.map ev ev (prepare (· ++ ·) n x y) = prepare m n (ev x) (ev y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [prepare_next,ih,hm]

theorem evalPairLaw (ev : List Bool → M)
    (hm : ∀ x y : List Bool, ev (x++y) = m (ev x) (ev y))
    (d k : ℕ) (x y : List Bool) :
    Prod.map ev ev (pairLaw (· ++ ·) d k x y) = pairLaw m d k (ev x) (ev y) := by
  have hp : ∀ i w, ev (pow (· ++ ·) w i) = pow m (ev w) i := by
    intro i w
    induction i with
    | zero => rfl
    | succ i ih => rw [pow,hm,ih,pow]
  have hs : ∀ i a b, Prod.map ev ev (swaps (· ++ ·) i a b) =
      swaps m i (ev a) (ev b) := by
    intro i
    induction i with
    | zero => intro a b; rfl
    | succ i ih =>
      intro a b
      rw [swaps,ih,hm,hm,swaps]
  simp only [pairLaw,hs,hp,← evalPrepare ev hm,Prod.map_fst,Prod.map_snd]

#check pairInfo
#check evalPairLaw
#print axioms prepare_apart
#print axioms prepare_length
#print axioms pairInfo
#print axioms evalPrepare
#print axioms evalPairLaw
end FastLaw
