import BSV2.MeterLower

/-! One finite program with the literal asymptotic equality in each convention. The decaying exponents analyze its attained worst-case cost and are never supplied as inputs. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

open Asymptotics Filter Real Cost Topology

def VanishingPower (T : ℕ → ℕ) (u v : ℕ → ℝ) :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 ≤ δ n ∧ (T n:ℝ) = u n * (v n)^(δ n)

theorem literal_uniform_time (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), RunsProblem b K R P ∧
      (∀ n, (quotients n).card ≤ totalWork b K R P n) ∧
      VanishingPower (totalWork b K R P) (fun n => Real.sqrt n) (fun n => logb 2 n) ∧
      VanishingPower (totalWork b K R P) (fun n => (n.sqrt:ℝ)) (fun n => (H n:ℝ)) := by
  obtain ⟨K,R,_,P,_,h,_,_,_,_,ht⟩ := uniform_time hb
  refine ⟨K,R,P,h,h.output_lower hb,⟨_,exponent_limit ?_ (fun ε he => (ht ε he).1)⟩,
    ⟨_,exponent_limit ?_ (fun ε he => (ht ε he).2)⟩⟩
  · have hlog : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
      (tendsto_logb_atTop (show (1:ℝ)<2 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:ℕ),hlog.eventually (eventually_gt_atTop 1)]
      with n hn hl
    have hx : 0 < n := by omega
    exact ⟨by positivity,h.sqrt_lower hb hn,hl⟩
  · filter_upwards [sqrt_to_top.eventually (eventually_gt_atTop 0),
      H_to_top.eventually (eventually_gt_atTop 1)] with n hm hh
    exact ⟨by exact_mod_cast hm,by exact_mod_cast h.floor_lower hb n,by exact_mod_cast hh⟩

end BSV2.RAM.Machine
