import BSV2.RAMSelect
import BSV2.Growth

/-! A fixed power of the generator's control limit fits the sparse budget. -/
namespace BSV2.Row
open Filter

theorem limit_pow_height_sq_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, H n < h^2 → RAM.limit n^k * (H n)^2 ≤ 2^(h/2) := by
  filter_upwards [Cost.ell_absorb_nat (4*(k+2)^2) 6] with n hn h hh
  have he : ell n ≤ (ell n)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Cost.ell_pos n) (by decide : 1 ≤ 3)
  have hi : 2*((ell n)^3*k + 2*ell n) ≤ 2*((k+2)*(ell n)^3) := by
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (ell n)^3*k + 2*(ell n)^3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
      _ = _ := by ring
  have h1 : (2*((ell n)^3*k + 2*ell n))^2 ≤ H n := by
    calc
      _ ≤ (2*((k+2)*(ell n)^3))^2 := Nat.pow_le_pow_left hi _
      _ = 4*(k+2)^2*(ell n)^6 := by ring
      _ ≤ _ := hn
  have h2 : 2*((ell n)^3*k + 2*ell n) ≤ h := by
    by_contra! hb
    exact (not_le_of_gt hh) ((Nat.pow_le_pow_left hb.le 2).trans h1)
  have h3 : (ell n)^3*k + 2*ell n ≤ h/2 := by omega
  calc
    _ = 2^((ell n)^3*k) * (H n)^2 := by rw [RAM.limit, ← pow_mul]
    _ ≤ 2^((ell n)^3*k) * (2^(ell n))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Cost.height_lt n).le _)
    _ = 2^((ell n)^3*k + 2*ell n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h3

end BSV2.Row

