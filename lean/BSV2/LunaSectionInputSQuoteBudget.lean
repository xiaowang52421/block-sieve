import BSV2.LunaSectionInputSQuote

/-! The rounded prices have a uniform budget, also for a varying exponent. -/
namespace BSV2.RAM.AtResolution
open Wave Boundary Cost Supply Filter Finset
noncomputable section

theorem height_rpow_bound (n : ℕ) : (H n : ℝ) ^ (2/(H n : ℝ)) ≤ 4 := by
  have hh : (0:ℝ) < H n := by exact_mod_cast Cost.H_pos n
  have hl : (H n : ℝ) ≤ (2:ℝ)^(H n) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=H n)).le
  calc
    _ ≤ ((2:ℝ)^(H n)) ^ (2/(H n : ℝ)) := Real.rpow_le_rpow hh.le hl (by positivity)
    _ = 4 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      have he : (H n : ℝ)*(2/(H n : ℝ)) = 2 := by field_simp
      rw [he]
      norm_num

theorem inputAmount_compare (n S : ℕ) {α β : ℝ} (hb : β ≤ α + 2/(H n : ℝ)) :
    inputAmount n S β ≤ 4 * inputAmount n S α := by
  have hh : (0:ℝ) < H n := by exact_mod_cast Cost.H_pos n
  have hh' : (1:ℝ) ≤ H n := by exact_mod_cast (Cost.H_pos n)
  have hp : (H n : ℝ) ^ (β-1/2) ≤ 4 * (H n : ℝ) ^ (α-1/2) := calc
    _ ≤ (H n : ℝ) ^ ((α-1/2)+2/(H n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hh' (by linarith)
    _ = (H n : ℝ) ^ (α-1/2) * (H n : ℝ) ^ (2/(H n : ℝ)) :=
      Real.rpow_add hh _ _
    _ ≤ (H n : ℝ) ^ (α-1/2) * 4 :=
      mul_le_mul_of_nonneg_left (height_rpow_bound n) (by positivity)
    _ = _ := mul_comm ..
  have ht := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ S by positivity)
  have hz : (0:ℝ) ≤ (n : ℝ)/(S : ℝ) := by positivity
  have hn : (0:ℝ) ≤ n.sqrt := by positivity
  unfold inputAmount
  linarith

theorem quote_budget (p d : ℕ) [Fact p.Prime] (β : ℕ → ℝ) (k : ℕ) {α : ℝ}
    (hβ : ∀ᶠ n : ℕ in atTop, 1/2 ≤ β n ∧ β n ≤ α + 2/(H n : ℝ)) :
    Budget α (k+9) (fun n S => ∑ j ∈ range (H n+3), (quoted p d β k n S j+1)) := by
  refine ⟨57600*(k+1),?_⟩
  filter_upwards [hβ,Cost.H_absorb_nat 1 2,parameter_eventually,Seed.ready p,
    Cost.profile_input_bound k] with n hb hh hl hr hp
  intro S hs
  have hn : H n * H n ≤ n.sqrt := by simpa only [one_mul,pow_two] using hh
  let h := hr _ _ hl hs
  have ht : ∀ j ∈ Cost.loop (H n),
      (((quoted p d β k n S j+1:ℕ):ℝ)*(H n:ℝ)) ≤ Cost.goal (h.design d) k (β n) j :=
    fun j _ => quoted_le_goal β h (by linarith only [hb.1]) hn
  have hu := hp p d (parameter n) S (h.design d) (β n)
    (fun j => quoted p d β k n S j) hb.1 hs hl ht
  change ((∑ j ∈ range (H n+3), (quoted p d β k n S j+1) : ℕ) : ℝ) ≤ _
  calc
    _ ≤ 14400 * ((k:ℝ)+1) * (ell n : ℝ)^(k+9) * inputAmount n S (β n) := hu
    _ ≤ 14400 * ((k:ℝ)+1) * (ell n : ℝ)^(k+9) * (4 * inputAmount n S α) :=
      mul_le_mul_of_nonneg_left (inputAmount_compare n S hb.2) (by positivity)
    _ = _ := by push_cast; ring

end
end BSV2.RAM.AtResolution