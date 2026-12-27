import BSV2.LunaSelectAPRSize
import BSV2.RAMDiscoverBase

/-! The sharper cutoff fits the existing capped-product search. -/
namespace BSV2.Cost
open Filter
noncomputable section

theorem sharpLimit_le_limit : ∀ᶠ n : ℕ in atTop, sharpLimit n ≤ RAM.limit n := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop 112)] with n hn
  refine (sharpLimit_pow n).trans ?_
  unfold RAM.limit
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  calc
    _ = (ell n)^2 * 112 := by ring
    _ ≤ (ell n)^2 * ell n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

theorem sharpParameter_smooth : ∀ᶠ n : ℕ in atTop,
    (∃ L : ℕ, 0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n) →
      Smooth n (sharpParameter n) := by
  filter_upwards [sharpLimit_le_limit] with n hn h
  obtain ⟨hp,ha,hl⟩ := sharpParameter_ok h
  exact ⟨hp,ha,hl.trans hn⟩

theorem sharp_select_ok : ∀ᶠ n : ℕ in atTop, ∀ (m s : RAM.Mem) (B : ℕ),
    (n+2)^3 ≤ B →
    RAM.Expr.Runs m (RAM.push (RAM.push s (sharpLimit n)) (RAM.threshold n)) B
      (RAM.searchCost (sharpLimit n)) (sharpParameter n) RAM.selectL := by
  filter_upwards [ell_absorb_nat 2 3, eventually_ge_atTop (1:ℕ), sharpLimit_le_limit]
    with n he hn hl
  intro m s B hB
  have hp := pow_pos (ell_pos n) 3
  have ht : ell n^3 < H n := by omega
  have hb := RAM.threshold_fits ht (by omega : 0<n) hB
  have hb' : RAM.threshold n * sharpLimit n ≤ B :=
    (Nat.mul_le_mul_left _ hl).trans hb
  exact RAM.select_ok m s (by unfold RAM.threshold; omega) hb'

end
end BSV2.Cost

