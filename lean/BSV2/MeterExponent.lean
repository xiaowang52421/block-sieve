import BSV2.MeterMain

/-! A literal vanishing exponent from a family of little-o bounds and a lower bound. The exponent is read off from the actual time function. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

open Asymptotics Filter Real Topology

noncomputable def excess (T u v : ℕ → ℝ) (n : ℕ) := logb (v n) (T n / u n)

theorem exponent_limit {T u v : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ T n ∧ 1 < v n)
    (ht : ∀ ε : ℝ, 0 < ε → T =o[atTop] (fun n => u n * (v n)^ε)) :
    Tendsto (excess T u v) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ excess T u v n ∧ T n = u n * (v n)^(excess T u v n) := by
  have hh : ∀ᶠ n in atTop, 0 ≤ excess T u v n ∧
      T n = u n * (v n)^(excess T u v n) := by
    filter_upwards [h] with n hn
    obtain ⟨hu,huT,hv⟩ := hn
    have hr := one_le_div hu |>.mpr huT
    refine ⟨logb_nonneg hv hr,?_⟩
    rw [excess,rpow_logb (zero_lt_one.trans hv) hv.ne' (zero_lt_one.trans_le hr),
      mul_div_cancel₀ _ hu.ne']
  refine ⟨tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩,hh⟩
  · exact hh.mono fun _ hn => hx.trans_le hn.1
  · filter_upwards [h,(ht (x/2) (by linarith)).eventuallyLE] with n hn hT
    obtain ⟨hu,huT,hv⟩ := hn
    have hp := hu.trans_le huT
    have hv' := zero_lt_one.trans hv
    simp only [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg
      (mul_nonneg hu.le (Real.rpow_nonneg hv'.le _))] at hT
    refine lt_of_le_of_lt (b:=x/2) ((logb_le_iff_le_rpow hv (div_pos hp hu)).mpr ?_) ?_
    · exact (div_le_iff₀ hu).mpr (hT.trans_eq (mul_comm ..))
    · linarith

theorem sqrt_le_card (hn : 2 ≤ n) :
    Real.sqrt n ≤ ((quotients n).card : ℝ) := by
  have hm : n.sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  have hd : 1 ≤ n / (n.sqrt+1) := Nat.div_pos hm (Nat.succ_pos _)
  have h : n.sqrt+1 ≤ (quotients n).card := by
    rw [← RAM.slots_card,RAM.slots]
    omega
  refine le_trans ?_ (Nat.cast_le.mpr h)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt n).le⟩

end BSV2.RAM.Machine
