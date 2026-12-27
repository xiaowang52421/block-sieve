import BSV2.MachineBounds
import BSV2.MachineRuntime

/-! Transfer the generated-kernel bounds to the attained hardware maximum.
The real logarithms use the same conversion as the classical RAM bound. -/
namespace BSV2.RAM.Machine.RuntimeRate
open Lower Cost Filter Asymptotics Real BSV2.RAM.Main
variable {b : ℕ} {α ε : ℝ}

private theorem logs (hn : 0 < n) (hh : 2 ≤ H n) :
    (ell n:ℝ) ≤ 2*(1+Real.logb 2 (Real.logb 2 (n:ℝ))) ∧
      0 ≤ 1+Real.logb 2 (Real.logb 2 (n:ℝ)) := by
  have hu : (H n:ℝ) ≤ Real.logb 2 n := by
    have hh' : (2:ℝ) ≤ H n := by exact_mod_cast hh
    linarith [(log_n_bounds hn).1, size_lower hn]
  have hp : (0:ℝ) < H n := by exact_mod_cast H_pos n
  have hlo := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) hp hu
  have hnon := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ H n by exact_mod_cast (show 1 ≤ H n by omega))
  have hcpos : 0 < Nat.clog 2 (H n) := Nat.clog_pos (by decide) (by omega)
  have hpow : (2:ℝ)^(Nat.clog 2 (H n)).pred < H n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < H n by omega)
  have hlog := Real.logb_lt_logb (show (1:ℝ)<2 by norm_num) (by positivity) hpow
  rw [log2pow] at hlog
  have heq : ((Nat.clog 2 (H n)).pred:ℝ)+1 = (Nat.clog 2 (H n):ℝ) := by
    exact_mod_cast Nat.succ_pred_eq_of_pos hcpos
  have hell : (ell n:ℝ) = (Nat.clog 2 (H n):ℝ)+1 := by simp [ell]
  exact ⟨by linarith,by linarith⟩

private theorem ell_literal (k : ℕ) :
    (fun n : ℕ => (ell n:ℝ)^k) =O[atTop]
      (fun n : ℕ => (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  apply IsBigO.of_bound ((2:ℝ)^k)
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with n hh hn
  obtain ⟨he,hp⟩ := logs (show 0<n by omega) hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (pow_nonneg hp _)]
  calc
    _ ≤ (2*(1+Real.logb 2 (Real.logb 2 (n:ℝ))))^k :=
      pow_le_pow_left₀ (by positivity) he _
    _ = _ := mul_pow ..

theorem literal_target (he : 0 ≤ ε) (k : ℕ) :
    (fun n : ℕ => Cost.target ε n*(ell n:ℝ)^k) =O[atTop]
      (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε *
        (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) :=
  (rate_compare he).mul (ell_literal k)

theorem of_atRate (he : 0 ≤ ε) (h : AtRate b ε) :
    ∃ (K R k : ℕ) (P : List Instr), Exact b K R P ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target ε n*(ell n:ℝ)^k) ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,T,h,ht⟩ := h
  obtain ⟨hc,hm,_⟩ := h.maximum
  have hw := h.worst_cost.trans ht
  exact ⟨K,R,k,P,⟨hc,hm⟩,hw,hw.trans (literal_target he k)⟩

theorem transfer_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), Exact b K R P ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target (α-1/2) n*(ell n:ℝ)^k) ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(α-1/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) :=
  of_atRate (sub_nonneg.mpr hl) (Machine.transfer_bound hb hu hl hh)

theorem balance_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), Exact b K R P ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target ((α-1/2)/2) n*(ell n:ℝ)^k) ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^((α-1/2)/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) :=
  of_atRate (div_nonneg (sub_nonneg.mpr hl) (by norm_num))
    (Machine.balance_bound hb hu hl hh)

end BSV2.RAM.Machine.RuntimeRate

