import BSV2.PaperModel

/-! Conversion of a single budget into both little-o estimates and both literal vanishing exponents for precisely the same time function. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Real

def NearLinear (T : ℕ → ℕ) : Prop :=
  (∀ ε : ℝ, 0 < ε →
    (fun n => (T n:ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
    (fun n => (T n:ℝ)) =o[atTop]
      (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε)) ∧
  VanishingPower T (fun n => Real.sqrt n) (fun n => logb 2 n) ∧
  VanishingPower T (fun n => (n.sqrt:ℝ)) (fun n => (H n:ℝ))

theorem decay {j T : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hl : ∀ n, (quotients n).card ≤ T n)
    (ht : Budgeted (fun n => 2*j n) k T) : NearLinear T := by
  have hd : Tendsto (fun n => 2*j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0<2)) hj
  have h₁ := fun ε (he : 0 < (ε:ℝ)) => ht.subpower hd he
  have h₂ := fun ε (he : 0 < (ε:ℝ)) => (h₁ ε he).trans_isBigO (goalRate_compare_rev he)
  refine ⟨fun ε he => ⟨h₁ ε he,h₂ ε he⟩,⟨_,exponent_limit ?_ h₁⟩,
    ⟨_,exponent_limit ?_ h₂⟩⟩
  · have hlog : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
      (tendsto_logb_atTop (show (1:ℝ)<2 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:ℕ),hlog.eventually (eventually_gt_atTop 1)]
      with n hn hv
    have hx : 0 < n := by omega
    exact ⟨by positivity,(sqrt_le_card hn).trans (Nat.cast_le.mpr (hl n)),hv⟩
  · filter_upwards [sqrt_to_top.eventually (eventually_gt_atTop 0),
      H_to_top.eventually (eventually_gt_atTop 1)] with n hm hh
    exact ⟨by exact_mod_cast hm, Nat.cast_le.mpr ((quotient_card_ge n).trans (hl n)),
      by exact_mod_cast hh⟩

end BSV2.Paper
