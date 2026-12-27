import BSV2.APRSharpEnd
import BSV2.LunaSelectAPRSize
import BSV2.LunaSelectAPRScanRate

/-! Literal base-two logarithms and the product in the paper. The first statement quantifies over all sufficiently large integers m, independently of the convolution input. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

open Supply

def logLength (m : ℕ) := Nat.clog 2 (Nat.clog 2 (m+1)) + 1

theorem logb_transfer {x t A : ℝ} (h : log x ≤ A*t*log (t+1)) :
    logb 2 x ≤ A*t*logb 2 (t+1) := by
  rw [logb,logb,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (log_nonneg (by norm_num))

theorem mem_candidates {L q : ℕ} (hL : 0 < L) :
    q ∈ candidates L ↔ q.Prime ∧ q-1 ∣ L := by
  rw [candidates,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by have := Nat.le_of_dvd hL h.2; omega,h⟩⟩

theorem apr :
    ∀ᶠ m : ℕ in atTop, ∃ L : ℕ, 0<L ∧ m^4 < allPrimes L ∧
      logb 2 ((L:ℝ)+1) ≤ 224*(logLength m:ℝ)*logb 2 ((logLength m:ℝ)+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 sharp_supply
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with m hn hm
  obtain ⟨L,hL,hp,hu⟩ := hN (m*m) (hn.trans (Nat.le_mul_of_pos_left m hm))
  rw [Nat.sqrt_eq] at hp
  have hl : logLength m = ell (m*m) := by
    rw [ell,← RAM.height_clog (Nat.mul_pos hm hm),Nat.sqrt_eq,logLength]
  refine ⟨L,hL,hp,?_⟩
  rw [hl]
  exact logb_transfer (sharp_log_bound (n:=m*m) hu)

theorem rank_log_succ {p n L : ℕ} [Fact p.Prime]
    (h : 0<L) (hu : L+1 ≤ sharpLimit n) :
    logb 2 ((Seed.rank p L:ℝ)+1) ≤ 454*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) := by
  apply logb_transfer
  have hr : (1:ℝ) ≤ Seed.rank p L := by exact_mod_cast (Seed.rank_bounds (p:=p) h).1
  have ht : (1:ℝ) ≤ ell n := by exact_mod_cast ell_pos n
  have hh := log_le_log (by positivity : (0:ℝ)<(Seed.rank p L:ℝ)+1)
    (show (Seed.rank p L:ℝ)+1 ≤ 2*Seed.rank p L by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hh
  have hx := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (ell n:ℝ)+1 by linarith)
  have hy := le_mul_of_one_le_left (log_nonneg (by linarith : (1:ℝ) ≤ (ell n:ℝ)+1)) ht
  linarith only [hh,hx,hy,sharp_rank_log_bound (p:=p) h hu]

theorem actual_supply (p : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, let L := RAM.tightParameter n
      0 < L ∧ n.sqrt^4 < allPrimes L ∧ n.sqrt^3 < goodPrimes p L ∧
      logb 2 ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      logb 2 ((Seed.rank p L:ℝ)+1) ≤ 454*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) := by
  filter_upwards [sharp_supply,RAM.tightParameter_eq,sqrt_to_top.eventually
    (eventually_ge_atTop (6*p))] with n hs he hp
  dsimp only
  rw [he]
  obtain ⟨hl,hm,hu⟩ := sharpParameter_ok hs
  refine ⟨hl,hm,?_,logb_transfer (sharp_log_bound hu),rank_log_succ hl hu⟩
  by_contra! hn
  have hb := loss (Fact.out : p.Prime).pos (sharpParameter n)
  exact hm.not_ge (hb.trans ((Nat.mul_le_mul hp hn).trans_eq (pow_succ' n.sqrt 3).symm))

end

end BSV2.Primes
