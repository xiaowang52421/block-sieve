import BSV2.RAMLookupTables

/-! Floor logarithms of the leading base-power digit. -/
namespace BSV2.RAM.Lookup

theorem log_block {N J x a : ℕ} (hN : N = 2^J) (h : N^a ≤ x) :
    Nat.log 2 x = a*J + Nat.log 2 (x / N^a) := by
  have hp : N^a = 2^(a*J) := by rw [hN, ← pow_mul, Nat.mul_comm J a]
  have hl : a*J ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by decide) (by rwa [← hp])
  rw [hp, Nat.log_div_base_pow]
  omega

theorem digit_lt {N x a : ℕ} (hN : 0 < N) (h : x < N^(a+1)) :
    x / N^a < N := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hN _)).mpr
  rwa [pow_succ, Nat.mul_comm] at h

end BSV2.RAM.Lookup
