import Length

namespace FastLaw.TM

open WG.Tape
open WG.Bin (val bit)

/-- Canonical little-endian word of width w, with high zeros retained.
Oversized inputs are interpreted modulo 2^w. -/
def fixed (w : ℕ) : ℕ → Bits :=
  Nat.rec (motive := fun _ => ℕ → Bits) (fun _ => [])
    (fun _ prev n => decide (n % 2 = 1) :: prev (n/2)) w

theorem fixed_succ (w n : ℕ) :
    fixed (w+1) n = decide (n % 2 = 1) :: fixed w (n/2) := rfl

@[simp] theorem fixed_length (w n : ℕ) : (fixed w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => rw [fixed_succ,List.length_cons,ih]

theorem fixed_val (w n : ℕ) : val (fixed w n) = n % 2^w := by
  induction w generalizing n with
  | zero => simp [fixed,val,Nat.mod_one]
  | succ w ih =>
    have bitval : bit (decide (n % 2 = 1)) = n % 2 := by
      have p := Nat.mod_lt n (by decide : 0 < 2)
      by_cases h : n % 2 = 1
      · simp [h,bit]
      · simp [show n % 2 = 0 by omega,bit]
    rw [fixed_succ,val,bitval,ih,pow_succ',Nat.mod_mul]

theorem fixed_exact {w n : ℕ} (h : n < 2^w) : val (fixed w n) = n := by
  rw [fixed_val,Nat.mod_eq_of_lt h]

@[simp] theorem fixed_self (u : Bits) : fixed u.length (val u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,fixed_succ,val,add_comm (bit a),Nat.mul_add_mod,
      Nat.mul_add_div (by decide : 0 < 2)]
    cases a <;> simp [bit,ih]

theorem fixed_unique (u : Bits) {w n : ℕ} (h : u.length = w) (e : val u = n) :
    u = fixed w n := by rw [← h,← e,fixed_self]

theorem fixed_mod (w n : ℕ) : fixed w (n % 2^w) = fixed w n := by
  have p := fixed_self (fixed w n)
  rw [fixed_length,fixed_val] at p
  exact p

theorem fixed_zero (w : ℕ) : fixed w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => rw [fixed_succ,List.replicate_succ]; simp [ih]

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem F.binaryAdd (a : F b x u) (c : F b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    F b x (fun i => fixed (u i).length (val (u i) + val (v i))) := by
  refine (a.modAdd c len).congr fun i => ?_
  have h := Add.value_mod false (u i) (v i) (len i)
  rw [show bit false = 0 from rfl,add_zero] at h
  exact (fixed_unique _ (Add.length false false (u i) (v i)) h).trans (fixed_mod _ _)

#print axioms fixed_length
#print axioms fixed_val
#print axioms fixed_exact
#print axioms fixed_self
#print axioms fixed_mod
#print axioms F.binaryAdd
end FastLaw.TM
