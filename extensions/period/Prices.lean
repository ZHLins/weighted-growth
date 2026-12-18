import LiftBudget

namespace FastLaw

def queryTariff (d : ℕ) : ℕ :=
  (N d + 1)*(N d * L d) + (N d)^2*(6*N d + 1) + N d + 2*d^3

def pairTariff (d : ℕ) : ℕ := 2*L d*(2*d^3) + d^2

def price (d : ℕ) : ℕ :=
  (N d+1) * queryTariff d + (N d)^2 * pairTariff d

private theorem common (d : ℕ) (hd : 0 < d) :
    let U := 2^(6*d^3)
    N d ≤ U ∧ L d ≤ U ∧ d^3 ≤ U ∧ d^2 ≤ U ∧ d ≤ U ∧ 1 ≤ U := by
  have h13 : d ≤ d^3 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)
  have h3 : d^3 ≤ 2^(6*d^3) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨N_tight d hd, (L_tight d hd).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    h3,(Nat.pow_le_pow_right hd (show 2 ≤ 3 by decide)).trans h3,
    h13.trans h3,lt_of_lt_of_le hd (h13.trans h3)⟩

private theorem price_aux {d U : ℕ} (hn : N d ≤ U) (hl : L d ≤ U) (h3 : d^3 ≤ U)
    (h2 : d^2 ≤ U) (u : 1 ≤ U) : price d ≤ 2^6 * U^4 := by
  have u2 : U ≤ U^2 := by simpa using Nat.pow_le_pow_right u (show 1 ≤ 2 by decide)
  have u3 : U^2 ≤ U^3 := Nat.pow_le_pow_right u (by decide)
  have u4 : U^3 ≤ U^4 := Nat.pow_le_pow_right u (by decide)
  have q : queryTariff d ≤ 16 * U^3 := by
    unfold queryTariff
    calc
      _ ≤ (U+1)*(U*U)+U^2*(6*U+1)+U+2*U := by gcongr
      _ ≤ _ := by linarith
  have p : pairTariff d ≤ 8 * U^2 := by
    unfold pairTariff
    calc
      _ ≤ 2*U*(2*U)+U := by gcongr
      _ ≤ _ := by linarith
  calc
    _ ≤ (U+1)*(16*U^3)+U^2*(8*U^2) := by unfold price;gcongr
    _ ≤ _ := by linarith

theorem price_upper (d : ℕ) (hd : 0 < d) : price d ≤ 2^(30*d^3) := by
  obtain ⟨hn,hl,h3,h2,_,u⟩ := common d hd
  have hp := pow_pos hd 3
  apply (price_aux hn hl h3 h2 u).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem sizes_aux {d U : ℕ} (hn : N d ≤ U) (hl : L d ≤ U) (h2 : d^2 ≤ U)
    (h1 : d ≤ U) (u : 1 ≤ U) :
    L d * N d * (d*d+1+d) + 1 ≤ 2^2 * U^3 ∧ WG.Bit.factor d (L d) + 1 ≤ 2^3 * U^3 := by
  have u2 : U ≤ U^2 := by simpa using Nat.pow_le_pow_right u (show 1 ≤ 2 by decide)
  have u3 : U^2 ≤ U^3 := Nat.pow_le_pow_right u (by decide)
  have hh : d*d ≤ U := by rwa [← sq]
  constructor
  · calc
      _ ≤ U*U*(U+1+U)+1 := by gcongr
      _ ≤ _ := by linarith
  · change L d * ((N d + 1) * (d*d+1+d) + 1) + 1 ≤ _
    calc
      _ ≤ U*((U+1)*(U+1+U)+1)+1 := by gcongr
      _ ≤ _ := by linarith

theorem pair_width (d : ℕ) (hd : 0 < d) :
    L d * N d * (d*d+1+d) + 1 ≤ 2^(20*d^3) := by
  obtain ⟨hn,hl,_,h2,h1,u⟩ := common d hd
  have hp := pow_pos hd 3
  apply (sizes_aux hn hl h2 h1 u).1.trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem factor_upper (d : ℕ) (hd : 0 < d) :
    WG.Bit.factor d (L d) + 1 ≤ 2^(21*d^3) := by
  obtain ⟨hn,hl,_,h2,h1,u⟩ := common d hd
  have hp := pow_pos hd 3
  apply (sizes_aux hn hl h2 h1 u).2.trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem amplitude_upper (d : ℕ) (hd : 0 < d) :
    WG.Bit.amplitude d (L d) ≤ 2^(2^(12*d^3)) := by
  obtain ⟨hn,_,_,_,_,u⟩ := common d hd
  have hp := pow_pos hd 3
  have hbase : 4*N d+3 ≤ 2^(9*d^3) := by
    calc
      _ ≤ 2^3 * 2^(6*d^3) := by omega
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  change (WG.Bit.factor d (L d)+1) * (4*N d+3)^N d ≤ _
  apply (Nat.mul_le_mul (factor_upper d hd) ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by positivity) hn))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^5 * d^3 * 2^(6*d^3) := by
      have hh := Nat.le_mul_of_pos_right (d^3) u
      linarith
    _ ≤ 2^5 * 2^(d^3) * 2^(6*d^3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms price_upper
#print axioms pair_width
#print axioms factor_upper
#print axioms amplitude_upper

end FastLaw
