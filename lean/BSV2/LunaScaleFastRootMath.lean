import BSV2.RAMScale

namespace BSV2.RAM

/-- The leading bits of the integer square root, read from high to low. -/
def rootPrefix (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := rootPrefix n k i
    let d := 2^(k-1-i)
    if (r+d)*(r+d) ≤ n then r+d else r

theorem rootPrefix_bounds (n k : ℕ) (hn : n < 2^k) (i : ℕ) (hi : i ≤ k) :
    let r := rootPrefix n k i
    r*r ≤ n ∧ n < (r+2^(k-i))*(r+2^(k-i)) := by
  induction i with
  | zero =>
    simp only [rootPrefix, Nat.sub_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_le,
      true_and]
    have hp : 0 < 2^k := pow_pos (by decide) _
    exact hn.trans_le (Nat.le_mul_of_pos_right _ hp)
  | succ i ih =>
    have h := ih (by omega)
    dsimp only at h ⊢
    have he : k-i = (k-1-i)+1 := by omega
    have he' : k-(i+1) = k-1-i := by omega
    rw [he, pow_succ] at h
    rw [rootPrefix, he']
    split
    · next hh =>
      constructor
      · exact hh
      · rw [show rootPrefix n k i + 2^(k-1-i) + 2^(k-1-i) =
            rootPrefix n k i + 2^(k-1-i)*2 by omega]
        exact h.2
    · next hh =>
      exact ⟨h.1, by omega⟩

theorem rootPrefix_final (n k : ℕ) (hn : n < 2^k) :
    rootPrefix n k k = n.sqrt := by
  have h := rootPrefix_bounds n k hn k le_rfl
  simp only [Nat.sub_self, pow_zero] at h
  apply le_antisymm
  · exact Nat.le_sqrt.mpr h.1
  · have hs := Nat.sqrt_le n
    by_contra! hh
    have hle : rootPrefix n k k + 1 ≤ n.sqrt := hh
    have := Nat.mul_le_mul hle hle
    omega

theorem rootClog_bound (n : ℕ) : Nat.clog 2 (n+1) ≤ 2*H n := by
  have hs : n.sqrt < 2^H n := Nat.lt_pow_succ_log_self (by decide) _
  have hn := Nat.lt_succ_sqrt n
  apply Nat.clog_le_of_le_pow
  rw [show 2*H n = H n + H n by omega, pow_add]
  have := Nat.mul_le_mul (show n.sqrt+1 ≤ 2^H n by omega)
    (show n.sqrt+1 ≤ 2^H n by omega)
  exact (Nat.succ_le_of_lt hn).trans this

end BSV2.RAM

