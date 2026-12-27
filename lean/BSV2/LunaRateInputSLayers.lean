import BSV2.LunaRateInputS
import BSV2.WavePlan

namespace BSV2.Cost

open Filter Supply Finset

noncomputable section

/-- Sum the physical layer charges at an arbitrary resolution. The same cutoff
works for all layouts and all eligible resolutions. -/
theorem profile_input_bound (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p d L S (D : Design p d n L S) (α : ℝ) (T : ℕ → ℕ),
      (1 : ℝ)/2 ≤ α → Resolution n S → Smooth n L →
      (∀ j ∈ loop (H n), ((T j+1 : ℕ) : ℝ)*(H n : ℝ) ≤ BSV2.Cost.goal D k α j) →
      ((∑ j ∈ loop (H n), (T j+1) : ℕ) : ℝ) ≤
        14400 * ((k : ℝ) + 1) * (ell n : ℝ)^(k+9) * inputAmount n S α := by
  filter_upwards [variable_resolution_input k 0] with n hn
  intro p d L S D α T ha hs hl ht
  let C : Counts := ⟨0,0,0,fun j => T j+1,0,0,0⟩
  have hc : Fits D α k 0 C :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ht, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have h := hn p d L S D α C ha hs hl hc
  simpa only [Counts.total, C, zero_add, add_zero] using h

end

end BSV2.Cost


