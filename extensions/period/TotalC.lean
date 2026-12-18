import WorkPrice
import EntryPrice
import SetupC


namespace FastLaw
open WG.EndToEnd WG.MachineC WG.Height WG.Guard
variable {d a : ℕ}

/-- The size parameter is the length of the framed dimension followed
by the framed canonical list. No nonemptiness assumption is needed. -/
theorem canonical_bits (A : Fin a → Matrix (Fin d) (Fin d) ℚ) :
    let s := (inputBits d (input A)).length
    a ≤ s ∧ ∀ i, InputBits (A i) s := by
  have size := total_exact A
  have cost : 2*a ≤ 2*a*(3*d*d+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  intro s
  unfold s
  constructor
  · omega
  intro i j k
  have bound := entry_size A i j k
  constructor <;> omega

#check canonical_bits
#print axioms canonical_bits
end FastLaw


/-!
Binary arithmetic with explicit iteration counts. Natural numbers represent
bit strings. Extracting a low bit and dropping or appending one bit are the
primitive operations. Counters for full adders and multiplier rounds are
bookkeeping, not data operands or time bounds for Lean evaluation.
-/

namespace FastLaw.Binary

structure SumResult where
  low : ℕ
  carry : ℕ
  steps : ℕ

/-- For a, b, c in {0,1} the temporary sum uses at most two bits. -/
def fullAdder (a b c : ℕ) : ℕ × ℕ :=
  let t := a+b+c
  (t%2,t/2)

theorem full_adder (a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    let r := fullAdder a b c
    r.1 < 2 ∧ r.2 < 2 ∧ r.1 + 2*r.2 = a+b+c ∧ a+b+c < 4 := by
  simp only [fullAdder]
  omega

/-- Compute from the low end, propagate one carry bit towards the high
end and append the low output bit when assembling the answer. -/
def sumBits : ℕ → ℕ → ℕ → ℕ → SumResult :=
  Nat.rec (fun _ _ c => ⟨0,c,0⟩) (fun _ prev x y c =>
    let t := fullAdder (x%2) (y%2) c
    let r := prev (x/2) (y/2) t.2
    ⟨2*r.low+t.1,r.carry,r.steps+1⟩)

theorem sum_correct (w x y c : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hc : c < 2) :
    let r := sumBits w x y c
    r.low + 2^w*r.carry = x+y+c ∧ r.low < 2^w ∧ r.carry < 2 ∧ r.steps = w := by
  induction w generalizing x y c with
  | zero =>
    change 0 + 2^0*c = _ ∧ 0 < 2^0 ∧ c < 2 ∧ 0 = 0
    omega
  | succ w ih =>
    rw [pow_succ] at hx hy
    let t := fullAdder (x%2) (y%2) c
    let r := sumBits w (x/2) (y/2) t.2
    obtain ⟨lo,hi,eq,_⟩ := full_adder (x%2) (y%2) c (by omega) (by omega) hc
    obtain ⟨a,b,d,e⟩ := ih (x/2) (y/2) t.2 (by omega) (by omega) hi
    change t.1 < 2 at lo
    change t.1 + 2*t.2 = _ at eq
    change r.low + 2^w*r.carry = _ at a
    change r.low < 2^w at b
    change 2*r.low+t.1 + 2^(w+1)*r.carry = _ ∧ 2*r.low+t.1 < 2^(w+1) ∧
      r.carry < 2 ∧ r.steps+1 = w+1
    rw [pow_succ,mul_right_comm (2^w) 2 r.carry]
    exact ⟨by omega,by omega,d,congrArg Nat.succ e⟩

theorem sum_fits (w x y : ℕ) (h : x+y < 2^w) :
    let r := sumBits w x y 0
    r.low = x+y ∧ r.carry = 0 ∧ r.steps = w := by
  obtain ⟨a,_,_,e⟩ := sum_correct w x y 0 (by omega) (by omega) (by decide)
  have z : (sumBits w x y 0).carry = 0 := by
    by_contra n
    have := Nat.le_mul_of_pos_right (2^w) (Nat.pos_of_ne_zero n)
    omega
  rw [z,mul_zero] at a
  exact ⟨by simpa using a,z,e⟩

structure Product where
  value : ℕ
  rounds : ℕ
  additions : ℕ

/-- Add the multiplicand exactly when the current multiplier bit is one. -/
def mask (x y : ℕ) := if y%2 = 0 then 0 else x

def round (w x y acc : ℕ) : SumResult := sumBits (2*w) (2*acc) (mask x y) 0

def partialProduct (w x : ℕ) : ℕ → ℕ → Product :=
  Nat.rec (fun _ => ⟨0,0,0⟩) (fun _ prev y =>
    let a := prev (y/2)
    let r := round w x y a.value
    ⟨r.low,a.rounds+1,a.additions+r.steps⟩)

def multiply (w x y : ℕ) : Product := partialProduct w x w y

theorem split_product (x y : ℕ) : 2*(x*(y/2))+mask x y = x*y := by
  have e : mask x y = x*(y%2) := by
    unfold mask
    split
    · rename_i h
      rw [h,mul_zero]
    · rename_i h
      rw [show y%2 = 1 by omega,mul_one]
  rw [e,mul_left_comm 2 x,← mul_add,Nat.div_add_mod]

theorem partial_correct (w x n y : ℕ) (hx : x < 2^w) (hn : n ≤ w) (hy : y < 2^n) :
    let z := partialProduct w x n y
    z.value = x*y ∧ z.value < 2^(w+n) ∧ z.rounds = n ∧ z.additions = 2*w*n := by
  induction n generalizing y with
  | zero =>
    rw [show y = 0 by omega]
    change 0 = x*0 ∧ 0 < 2^(w+0) ∧ 0 = 0 ∧ 0 = 2*w*0
    simp
  | succ n ih =>
    have le : x*y < 2^(w+(n+1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    have cap := lt_of_lt_of_le le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w+(n+1) ≤ 2*w))
    rw [pow_succ] at hy
    let a := partialProduct w x n (y/2)
    obtain ⟨val,_,r,t⟩ := ih (y/2) (by omega) (by omega)
    change a.value = x*(y/2) at val
    have step : 2*a.value + mask x y = x*y := by rw [val,split_product]
    obtain ⟨lo,_,calls⟩ := sum_fits (2*w) (2*a.value) (mask x y) (by rwa [step])
    change (round w x y a.value).low = _ at lo
    change (round w x y a.value).steps = _ at calls
    change (round w x y a.value).low = x*y ∧ (round w x y a.value).low < 2^(w+(n+1)) ∧
      a.rounds+1 = n+1 ∧ a.additions+(round w x y a.value).steps = 2*w*(n+1)
    rw [lo,step,calls,Nat.mul_succ]
    exact ⟨rfl,le,congrArg Nat.succ r,congrArg (· + 2*w) t⟩

theorem multiply_correct (w x y : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    let z := multiply w x y
    z.value = x*y ∧ z.value < 2^(2*w) ∧ z.rounds = w ∧ z.additions = 2*w*w := by
  obtain ⟨v,b,r,a⟩ := partial_correct w x w y hx le_rfl hy
  rw [← two_mul] at b
  exact ⟨v,b,r,a⟩

/-- The actual (n+1)-st round sees the top n+1 multiplier bits.
The shifted partial product fits in 2w bits even before the addition,
and the outgoing carry is zero at every such addition. -/
theorem intermediate (w x y n : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hn : n < w) :
    let v := y / 2^(w-(n+1))
    let a := partialProduct w x n (y / 2^(w-n))
    let r := round w x v a.value
    2*a.value < 2^(2*w) ∧ mask x v < 2^w ∧
      r.low = x*v ∧ r.low < 2^(w+(n+1)) ∧ r.carry = 0 ∧ r.steps = 2*w := by
  intro v a r
  have len : v < 2^(n+1) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(w-(n+1)))).mpr
    rwa [← pow_add,Nat.add_sub_of_le hn]
  have split : v/2 = y/2^(w-n) := by
    unfold v
    rw [Nat.div_div_eq_div_mul,← pow_succ,show w-(n+1)+1 = w-n by omega]
  have bound : x*v < 2^(w+(n+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx len
  have le := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : w+(n+1) ≤ 2*w))
  rw [pow_succ] at len
  have av : a.value = x*(v/2) := by
    unfold a
    rw [← split]
    exact (partial_correct w x n (v/2) hx hn.le (by omega)).1
  have total : 2*a.value+mask x v = x*v := by rw [av,split_product]
  have p := sum_fits (2*w) (2*a.value) (mask x v) (by rwa [total])
  have ok : r.low = x*v := p.1.trans total
  exact ⟨by omega,by unfold mask; split <;> omega,ok,ok.trans_lt bound,p.2⟩

/-- Charge one unit per full adder and one per multiplier round. -/
theorem multiply_charge (w x y : ℕ) (hw : 3 ≤ w) (hx : x < 2^w) (hy : y < 2^w) :
    let z := multiply w x y
    z.rounds + z.additions ≤ w^3 := by
  intro z
  obtain ⟨_,_,r,a⟩ := multiply_correct w x y hx hy
  have b : 1+2*w ≤ w^2 := by nlinarith
  unfold z
  rw [r,a,pow_succ]
  simpa only [add_mul,one_mul] using Nat.mul_le_mul_right w b

def signed (w : ℕ) (x y : ℤ) : ℤ :=
  (x.sign*y.sign) * ((multiply w x.natAbs y.natAbs).value : ℤ)

theorem signed_correct (w : ℕ) (x y : ℤ) (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    signed w x y = x*y ∧ (signed w x y).natAbs < 2^(2*w) := by
  have v := multiply_correct w _ _ hx hy
  have eq : signed w x y = x*y := by
    rw [signed,v.1,← Int.sign_mul,← Int.natAbs_mul,Int.sign_mul_natAbs]
  exact ⟨eq,by rw [eq,Int.natAbs_mul,← v.1]; exact v.2.1⟩

#print axioms full_adder
#print axioms sum_correct
#print axioms sum_fits
#print axioms split_product
#print axioms partial_correct
#print axioms multiply_correct
#print axioms intermediate
#print axioms multiply_charge
#print axioms signed_correct
end FastLaw.Binary


namespace FastLaw.Division

/-- One Euclidean step. At remainder zero the state stays fixed. -/
def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

def euclid (a b : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (a,b) (fun _ p => euclidStep p)

theorem euclid_succ (a b k : ℕ) :
    euclid a b (k+1) = euclidStep (euclid a b k) := rfl

private theorem step_gcd (p : ℕ × ℕ) :
    Nat.gcd (euclidStep p).1 (euclidStep p).2 = Nat.gcd p.1 p.2 := by
  rcases p with ⟨a,b⟩
  by_cases h : b = 0
  · simp [euclidStep,h]
  · simp only [euclidStep, ite_eq_right h]
    rw [Nat.gcd_comm b (a%b),← Nat.gcd_rec b a,Nat.gcd_comm]

theorem euclid_invariant (a b k : ℕ) :
    Nat.gcd (euclid a b k).1 (euclid a b k).2 = Nat.gcd a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [euclid_succ,step_gcd,ih]

theorem euclid_bound (a b k : ℕ) :
    (euclid a b k).1 ≤ max a b ∧ (euclid a b k).2 ≤ max a b := by
  induction k with
  | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
  | succ k ih =>
    rw [euclid_succ,euclidStep]
    split
    · exact ih
    · exact ⟨ih.2,(Nat.mod_le _ _).trans ih.1⟩

/-- The second component loses at least one bit every two steps. -/
theorem euclid_half (p : ℕ × ℕ) :
    2 * (euclidStep (euclidStep p)).2 ≤ p.2 := by
  rcases p with ⟨a,b⟩
  by_cases hb : b = 0
  · simp [euclidStep,hb]
  by_cases hr : a % b = 0
  · simp [euclidStep,hb,hr]
  simp only [euclidStep,ite_eq_right hb,ite_eq_right hr]
  have less := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have l := Nat.mod_lt b (Nat.pos_of_ne_zero hr)
  have r : b % (a%b) ≤ b - (a%b) := by
    rw [Nat.mod_eq_sub_mod less.le]
    exact Nat.mod_le _ _
  omega

theorem euclid_decay (a b w : ℕ) : 2^w * (euclid a b (2*w)).2 ≤ b := by
  induction w with
  | zero => simp [euclid]
  | succ w ih =>
    rw [Nat.mul_succ,euclid_succ,euclid_succ,pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (euclid_half _)).trans ih

theorem euclid_gcd {a b w : ℕ} (hb : b < 2^w) :
    euclid a b (2*w) = (Nat.gcd a b,0) := by
  have z : (euclid a b (2*w)).2 = 0 := by
    by_contra h
    exact (Nat.not_le_of_lt hb)
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (euclid_decay a b w))
  have inv := euclid_invariant a b (2*w)
  rw [z,Nat.gcd_zero_right] at inv
  exact Prod.ext inv z

/-- Shift the remainder and append the next bit. -/
def trial (p : ℕ × ℕ) (c : Bool) := 2*p.2 + c.toNat

/-- A quotient bit and its optional subtraction. Neither division nor
remainder is used in this recurrence. -/
def pushBit (d : ℕ) (p : ℕ × ℕ) (c : Bool) : ℕ × ℕ :=
  if d ≤ trial p c then (2*p.1+1,trial p c-d) else (2*p.1,trial p c)

/-- Scan the first k bits of the w-bit numerator, most significant bit first. -/
def longDiv (n d w : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun k p => pushBit d p (n.testBit (w-(k+1))))

theorem longDiv_succ (n d w k : ℕ) :
    longDiv n d w (k+1) = pushBit d (longDiv n d w k) (n.testBit (w-(k+1))) := rfl

private theorem bit_repr (n i : ℕ) :
    (n.testBit i).toNat = n / 2^i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (n / 2^i) (by decide : 0 < 2)
  by_cases e : n / 2^i % 2 = 1
  · simp [e]
  · simp [show n / 2^i % 2 = 0 by omega]

private theorem push_inv (d : ℕ) (p : ℕ × ℕ) (c : Bool) (h : p.2 < d) :
    (pushBit d p c).2 + d * (pushBit d p c).1 = 2 * (p.2 + d*p.1) + c.toNat ∧
      (pushBit d p c).2 < d := by
  have cb : c.toNat ≤ 1 := by cases c <;> decide
  have z : trial p c + d*(2*p.1) = 2*(p.2+d*p.1)+c.toNat := by unfold trial; ring
  have u : trial p c < 2*d := by unfold trial; omega
  rw [← z,pushBit]
  split
  · simp only [Nat.mul_add, Nat.mul_one]
    constructor <;> omega
  · exact ⟨rfl, by omega⟩

private theorem scan_inv {n d w k : ℕ} (hn : n < 2^w) (hd : 0 < d) (hk : k ≤ w) :
    (longDiv n d w k).2 + d*(longDiv n d w k).1 = n / 2^(w-k) ∧
      (longDiv n d w k).2 < d := by
  induction k with
  | zero => simp [longDiv,Nat.div_eq_of_lt hn,hd]
  | succ k ih =>
    have prev := ih (by omega)
    have s := push_inv d (longDiv n d w k) (n.testBit (w-(k+1))) prev.2
    rw [prev.1,bit_repr,show w-k = w-(k+1)+1 by omega,pow_succ,
      ← Nat.div_div_eq_div_mul,Nat.div_add_mod] at s
    exact s

theorem longDiv_prefix {n d w k : ℕ} (hn : n < 2^w) (hd : 0 < d) (hk : k ≤ w) :
    longDiv n d w k = (n / 2^(w-k) / d, (n / 2^(w-k)) % d) := by
  obtain ⟨q,r⟩ := (Nat.div_mod_unique hd).mpr (scan_inv hn hd hk)
  exact Prod.ext q.symm r.symm

theorem longDiv_spec {n d w : ℕ} (hn : n < 2^w) (hd : 0 < d) :
    longDiv n d w w = (n/d,n%d) := by
  simpa using longDiv_prefix hn hd (le_refl w)

theorem longDiv_bound {n d w k : ℕ} (hn : n < 2^w) (hd : 0 < d) (hk : k ≤ w) :
    (longDiv n d w k).1 < 2^k ∧ (longDiv n d w k).2 < 2^k ∧
      (longDiv n d w k).2 < d := by
  have small : n / 2^(w-k) < 2^k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le hk]
    exact hn
  rw [longDiv_prefix hn hd hk]
  exact ⟨(Nat.div_le_self _ _).trans_lt small,
    (Nat.mod_le _ _).trans_lt small, Nat.mod_lt _ hd⟩

/-- Even the shifted values before comparison and subtraction fit in the
available w bits. The second bound gives the one-subtraction invariant. -/
theorem longDiv_temporary {n d w k : ℕ} (hn : n < 2^w) (hd : 0 < d) (hk : k < w) :
    let p := longDiv n d w k
    let c := n.testBit (w-(k+1))
    2*p.1+1 < 2^w ∧ trial p c < 2*d ∧ trial p c < 2^w ∧ trial p c-d < 2^w := by
  intro p c
  have q : p.1 < 2^k ∧ p.2 < 2^k ∧ p.2 < d := longDiv_bound hn hd hk.le
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ w from hk)
  rw [pow_succ] at le
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  unfold trial
  omega

/-- A counted Euclidean computation using the bit scanner. The final field
counts applications of pushBit. Once the remainder vanishes it is frozen. -/
def binaryEuclid (a b w : ℕ) : ℕ → (ℕ × ℕ) × ℕ :=
  Nat.rec ((a,b),0) (fun _ t =>
    if t.1.2 = 0 then t else
      ((t.1.2,(longDiv t.1.1 t.1.2 w w).2),t.2+w))

theorem binaryEuclid_prefix {a b w : ℕ} (ha : a < 2^w) (hb : b < 2^w) (k : ℕ) :
    (binaryEuclid a b w k).1 = euclid a b k ∧ (binaryEuclid a b w k).2 ≤ k*w := by
  induction k with
  | zero => simp [binaryEuclid,euclid]
  | succ k ih =>
    have small : (euclid a b k).1 < 2^w :=
      (euclid_bound a b k).1.trans_lt (max_lt ha hb)
    have step : binaryEuclid a b w (k+1) =
        let t := binaryEuclid a b w k
        if t.1.2 = 0 then t else
          ((t.1.2,(longDiv t.1.1 t.1.2 w w).2),t.2+w) := rfl
    rw [step,euclid_succ,euclidStep,Nat.succ_mul]
    simp only [ih.1]
    split
    · exact ⟨ih.1,ih.2.trans (Nat.le_add_right _ _)⟩
    · rename_i nz
      rw [longDiv_spec small (Nat.pos_of_ne_zero nz)]
      exact ⟨rfl,Nat.add_le_add_right ih.2 _⟩

theorem binaryEuclid_spec {a b w : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    (binaryEuclid a b w (2*w)).1 = (Nat.gcd a b,0) ∧
      (binaryEuclid a b w (2*w)).2 ≤ 2*w*w := by
  rw [← euclid_gcd hb]
  exact binaryEuclid_prefix ha hb _

/-- Width during any active call to the divider, with no restriction on
how many subsequent idle Euclidean steps are requested. -/
theorem binaryEuclid_width {a b w : ℕ} (ha : a < 2^w) (hb : b < 2^w) (k : ℕ) :
    let p := (binaryEuclid a b w k).1
    p.1 ≤ max a b ∧ p.2 ≤ max a b ∧
    (p.2 ≠ 0 → ∀ j < w,
      let q := longDiv p.1 p.2 w j
      let c := p.1.testBit (w-(j+1))
      2*q.1+1 < 2^w ∧ trial q c < 2*p.2 ∧ trial q c < 2^w ∧ trial q c-p.2 < 2^w) := by
  intro p
  have bound : p.1 ≤ max a b ∧ p.2 ≤ max a b := by
    unfold p
    rw [(binaryEuclid_prefix ha hb k).1]
    exact euclid_bound a b k
  exact ⟨bound.1,bound.2,fun nz _ lt =>
    longDiv_temporary (bound.1.trans_lt (max_lt ha hb)) (Nat.pos_of_ne_zero nz) lt⟩

#print axioms euclid_half
#print axioms euclid_decay
#print axioms euclid_bound
#print axioms euclid_gcd
#print axioms longDiv_prefix
#print axioms longDiv_spec
#print axioms longDiv_bound
#print axioms longDiv_temporary
#print axioms binaryEuclid_prefix
#print axioms binaryEuclid_spec
#print axioms binaryEuclid_width

end FastLaw.Division

namespace FastLaw.Division
open FastLaw.Binary
variable {a b w d : ℕ}

/-- The complement is taken in exactly w places. An extra incoming one
turns this addition into a comparison and a conditional subtraction. -/
def difference (w a b : ℕ) := sumBits w a (2^w-1-b) 1

theorem difference_spec (ha : a < 2^w) (hb : b < 2^w) :
    let r := difference w a b
    r.steps = w ∧ (r.carry = 1 ↔ b ≤ a) ∧ (b ≤ a → r.low = a-b) := by
  let r := difference w a b
  have hr := sum_correct w a (2^w-1-b) 1 ha (by omega) (by decide)
  change r.low + 2^w*r.carry = _ ∧ r.low < 2^w ∧ r.carry < 2 ∧ r.steps = w at hr
  obtain ⟨eq,low,carry,steps⟩ := hr
  refine ⟨steps,?_,?_⟩
  · change r.carry = 1 ↔ _
    rcases (show r.carry = 0 ∨ r.carry = 1 by omega) with h|h <;>
      rw [h] at eq ⊢ <;> simp only [Nat.mul_zero,Nat.mul_one] at eq <;> omega
  · change _ → r.low = _
    rcases (show r.carry = 0 ∨ r.carry = 1 by omega) with h|h <;>
      rw [h] at eq <;> simp only [Nat.mul_zero,Nat.mul_one] at eq <;> omega

def push (w d : ℕ) (p : ℕ × ℕ) (c : Bool) : ℕ × ℕ :=
  let z := difference w (trial p c) d
  if z.carry = 1 then (2*p.1+1,z.low) else (2*p.1,trial p c)

def divBits (n d w : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun k p => push w d p (n.testBit (w-(k+1))))

theorem divBits_prefix (ha : a < 2^w) (hb : b < 2^w) (pos : 0 < b) (k : ℕ) (hk : k ≤ w) :
    divBits a b w k = longDiv a b w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : divBits a b w (k+1) =
        push w b (divBits a b w k) (a.testBit (w-(k+1))) := rfl
    rw [e,ih (by omega),longDiv_succ]
    have small := (longDiv_temporary ha pos (show k < w by omega)).2.2.1
    have h := difference_spec small hb
    simp only [push,pushBit,h.2.1]
    split
    next ok => rw [h.2.2 ok]
    next => rfl

theorem divBits_spec (ha : a < 2^w) (hb : b < 2^w) (pos : 0 < b) :
    divBits a b w w = (a/b,a%b) :=
  (divBits_prefix ha hb pos w le_rfl).trans (longDiv_spec ha pos)

def gcdBits (a b w : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (a,b) (fun _ p =>
    if p.2 = 0 then p else (p.2,(divBits p.1 p.2 w w).2))

theorem gcdBits_iter (ha : a < 2^w) (hb : b < 2^w) (k : ℕ) :
    gcdBits a b w k = euclid a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : gcdBits a b w (k+1) =
        let p := gcdBits a b w k
        if p.2 = 0 then p else (p.2,(divBits p.1 p.2 w w).2) := rfl
    rw [h,ih,euclid_succ]
    obtain ⟨u,v⟩ := euclid_bound a b k
    simp only [euclidStep]
    split
    next => rfl
    next ne => rw [divBits_spec (u.trans_lt (max_lt ha hb)) (v.trans_lt (max_lt ha hb))
      (Nat.pos_of_ne_zero ne)]

theorem gcdBits_spec (ha : a < 2^w) (hb : b < 2^w) :
    gcdBits a b w (2*w) = (Nat.gcd a b,0) :=
  (gcdBits_iter ha hb _).trans (euclid_gcd hb)

#print axioms difference_spec
#print axioms divBits_spec
#print axioms gcdBits_spec
end FastLaw.Division

namespace FastLaw.Hom
open FastLaw.Binary FastLaw.Division

/-- Local bit routines. The multiplication counter counts outer rounds
and full adders. For the Euclidean loop we allow w one-bit additions
per quotient bit, including the comparison by complementation. -/
def Arithmetic (w : ℕ) : Prop :=
  ∀ x y : ℕ, x < 2^w → y < 2^w →
    (Binary.multiply w x y).value = x*y ∧
    (Binary.multiply w x y).rounds + (Binary.multiply w x y).additions ≤ w^3 ∧
    (0 < y → divBits x y w w = (x/y,x%y)) ∧
    gcdBits x y w (2*w) = (Nat.gcd x y,0) ∧
    (binaryEuclid x y w (2*w)).2*w ≤ 2*w^3

theorem arithmetic (d s : ℕ) (hd : 0 < d) : Arithmetic (width d s) := by
  let w := width d s
  have e : 2 ≤ 40*d^3 := by have := pow_pos hd 3; omega
  have hw : 3 ≤ w := (show 3 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_right (by decide) e).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)))
  intro x y hx hy
  refine ⟨(multiply_correct w x y hx hy).1,multiply_charge w x y hw hx hy,
    fun hy' => divBits_spec hx hy hy',gcdBits_spec hx hy,?_⟩
  exact (Nat.mul_le_mul_right w (binaryEuclid_spec hx hy).2).trans_eq (by unfold w; ring)

#print axioms arithmetic
end FastLaw.Hom

namespace FastLaw.Hom
open WG.Height
variable {a d s : ℕ}

/-- Selection instrumented with the actual arguments passed to the table. -/
def execute (A : Fin a → Mat ℚ d) :
    ℕ → List (Mat ℚ d) → List (Mat ℚ d) → List (Mat ℚ d) × List (Request d) :=
  Nat.rec (fun B _ => (B,[])) (fun _ prev B Q => match Q with
    | [] => (B,[])
    | X::T =>
      let z := if reject (degree d) B X then prev B T
               else prev (X::B) (children A X ++ T)
      (z.1,(B,X)::z.2))

theorem execute_eq (A : Fin a → Mat ℚ d) (k : ℕ) (B Q : List (Mat ℚ d)) :
    execute A k B Q = (run A (degree d) (reject (degree d)) k B Q,trace A k B Q) := by
  induction k generalizing B Q with
  | zero => rfl
  | succ k ih =>
    cases Q with
    | nil => rfl
    | cons X Q =>
      rw [run_cons]
      have step : execute A (k+1) B (X::Q) =
          let z := if reject (degree d) B X then execute A k B Q
                   else execute A k (X::B) (children A X ++ Q)
          (z.1,(B,X)::z.2) := rfl
      have step' : trace A (k+1) B (X::Q) =
          (B,X)::(if reject (degree d) B X then trace A k B Q
                   else trace A k (X::B) (children A X ++ Q)) := rfl
      rw [step,step']
      split <;> rw [ih]

def lengthBits (A : Fin a → Mat ℚ d) :=
  (WG.EndToEnd.inputBits d (WG.MachineC.input A)).length

def CheckedQueue (A : Fin a → Mat ℚ d) (s : ℕ) : Prop :=
  ∀ X ∈ short A (N d+1),
    InputBits X (queueBits d s) ∧
    (∀ T : Finset (Slot d), (∏ t ∈ T, (X t.1 t.2).den).size + 1 ≤ queueBits d s) ∧
    (∀ i j, (denominator X / (X i j).den).size + 1 ≤ queueBits d s ∧
      (numerator X i j).natAbs.size + 1 ≤ queueBits d s) ∧
    ∀ r, InputBits (X * A r) (queueBits d s) ∧
      (∀ i j T, RatBudget (queueBits d s) (dotSum X (A r) i j T)) ∧
      (∀ i j k, TempBudget (temporaryBits d s) (X i k) (A r k j)) ∧
      (∀ i j k T, TempBudget (temporaryBits d s) (dotSum X (A r) i j T) (X i k * A r k j))

theorem queue_bound (A : Fin a → Mat ℚ d) (hd : 0 < d) (h : ∀ i, InputBits (A i) s) :
    CheckedQueue A s := by
  intro X hx
  obtain ⟨x,_,_,parts,num⟩ := short_entry_price A hd h X hx
  refine ⟨x,parts,num,?_⟩
  intro r
  obtain ⟨b,_,_,p,t,u⟩ := entry_price A hd h X (A r) hx (input_short A r)
  exact ⟨b,p,t,u⟩

def CheckedTables (A : Fin a → Mat ℚ d) (s : ℕ) : Prop :=
  ∀ q ∈ requests A,
    Bareiss.SafeTable A s (degree d) q.1.get q.2 ∧
    ∀ i j, ∀ T : Finset (Slot d), ∀ e ≤ degree d,
      let X := Bareiss.extend q.1.get q.2 i
      let Y := Bareiss.extend q.1.get q.2 j
      ((∑ t ∈ T, numerator X t.1 t.2 * numerator Y t.1 t.2)^e).natAbs
        ≤ 2^(2^(33*d^3)*(s+1))

def CheckedPairs (A : Fin a → Mat ℚ d) (s : ℕ) : Prop :=
    ∀ x ∈ basis A, ∀ y ∈ basis A, ∃ u v : List (Fin a),
      u ≠ [] ∧ v ≠ [] ∧ u.length ≤ N d ∧ v.length ≤ N d ∧
      (u.map A).prod = x ∧ (v.map A).prod = y ∧
      (integerPairTest A u v = true ↔ wordValue (pair d).1 x y = wordValue (pair d).2 x y) ∧
      evalSafe A u v (2^(24*d^3)*(s+1))

/-- Quantitative correctness in the stated arithmetic cost model on
canonical inputs, with the actual framed bit length. -/
theorem total_bound (A : Fin a → Mat ℚ d) (hd : 0 < d) (ha : 0 < a) :
    let s := lengthBits A
    (answer A = true ↔ Slow A) ∧ (answer A = false ↔ WG.Public.Free A) ∧
    (Setup.setup d).value = FastLaw.B d ∧
    (Setup.setup d).gcdCalls + (Setup.setup d).lcmCalls ≤ 2*d^2+3*d ∧
    (Setup.setup d).remainderRounds ≤ 4*d^3+6*d^2 ∧
    execute A ((capacity d+1)*a) [] (List.ofFn A) = (basis A,requests A) ∧
    (basis A).length ≤ capacity d ∧ capacity d ≤ 2^(6*d^3) ∧
    (requests A).length ≤ (capacity d+1)*a ∧
    total A initialization ≤ (N d+1)^3*a ∧ total A work ≤ (N d+1)^4*a ∧
    CheckedQueue A s ∧ CheckedTables A s ∧ CheckedPairs A s ∧
    Arithmetic (width d s) ∧
    instructions A s ≤ 2^(50*d^3)*(s+1) ∧ bitCharge A s ≤ 2^(170*d^3)*(s+1)^4 := by
  intro s
  obtain ⟨le,h⟩ := canonical_bits A
  obtain ⟨u,v,b,c⟩ := homogeneous A hd ha
  exact ⟨u,v,(Setup.setup_spec d).1,Setup.calls d,Setup.rounds d,execute_eq A _ _ _,b,c,
    (requests_spec A).1,(table_work A).1,(table_work A).2,queue_bound A hd h,
    fun q hq => ⟨every_table A hd h q hq,every_input A hd h q hq⟩,
    every_pair A hd h,arithmetic d s hd,budget A hd le,bit_bound A hd le⟩

#print CheckedQueue
#print CheckedTables
#print CheckedPairs
#print instructions
#print bitCharge
#check total_bound
#print axioms execute_eq
#print axioms queue_bound
#print axioms total_bound
end FastLaw.Hom
