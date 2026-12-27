import BSV2.APRPaper
import BSV2.LunaEdgesAPRFastBounds
import BSV2.LunaScaleAPRRank

/-! One fixed search computes the witness with logarithmic size and logarithmic running-time bounds at the same input. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

open RAM Supply

theorem setup_log (n : ℕ) :
    logb 2 (tightSetupTime n : ℝ) ≤ 800*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) := by
  apply logb_transfer
  have hp : 0 < tightSetupTime n := by unfold tightSetupTime; omega
  have ht : (tightSetupTime n : ℝ) ≤ (2:ℝ)^(50*span (ell n)) := by
    exact_mod_cast tight_setup_bound n
  have hu := log_le_log (show (0:ℝ) < (tightSetupTime n:ℝ) by positivity) ht
  rw [log_pow] at hu
  unfold span at hu
  push_cast at hu
  have he := mul_le_mul_of_nonneg_left (bits_log_bound (ell_pos n))
    (show (0:ℝ) ≤ 400*(ell n:ℝ) by positivity)
  nlinarith only [he,hu]

theorem uniform_apr (p : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, let L := tightParameter n
      0 < L ∧ n.sqrt^4 < allPrimes L ∧ n.sqrt^3 < goodPrimes p L ∧
      Seed.rank p L ∣ Supply.degree p L ∧
      logb 2 ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      logb 2 ((Seed.rank p L:ℝ)+1) ≤ 454*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      logb 2 (tightSetupTime n:ℝ) ≤ 800*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      ∀ m s : Mem, Expr.Runs m (push s n) (2^wordBits n 3-1) (tightSetupTime n) L
        tightFastDiscover := by
  filter_upwards [actual_supply p,eventually_ge_atTop (1:ℕ)] with n hs hn
  obtain ⟨hL,hp,hg,hl,he⟩ := hs
  refine ⟨hL,hp,hg,Seed.rank_dvd_degree hL,hl,he,setup_log n,fun m s => ?_⟩
  have hb := word_fits n (by decide : 0 < 3)
  exact tight_fast_discover_ok m s hn (by omega)

end

end BSV2.Primes
