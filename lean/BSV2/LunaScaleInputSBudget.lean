import BSV2.LunaScaleInputSMask
import BSV2.LunaSpaceInputSProgram
import BSV2.LunaRateInputSBudget

/-! Sum the mask and layer charges at an arbitrary legal resolution. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Cost Filter Finset

noncomputable section

theorem mask_input_budget (p : ℕ) [Fact p.Prime] (α : ℝ) :
    Budget α 0 (layerTime (fun n S j => maskCost p n S j)) := by
  apply Budget.linear α 44
  filter_upwards [parameter_eventually, Seed.ready p, eventually_ge_atTop 1] with n hn hr hp
  intro S hs
  have hh := Main.Job.masks_input_bound (hr (parameter n) S hn hs) hp
  exact hh.trans (by omega : 44*n.sqrt ≤ 44*(n.sqrt+1))

theorem long_of_masked {p d b N k : ℕ} [Fact p.Prime] {α : ℝ}
    {T : ℕ → ℕ → ℕ → ℕ} (hb : Budget α k (layerTime T))
    (h₁ : MaskedLayers p d b N T false 11)
    (h₂ : MaskedLayers p d b N T false 12)
    (h₃ : MaskedLayers p d b N T true 11) : LongProgram p d b α := by
  have he (n S : ℕ) :
      layerTime (fun n S j => maskCost p n S j+T n S j) n S ≤
        layerTime (fun n S j => maskCost p n S j) n S + layerTime T n S := by
    unfold layerTime
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    change maskCost p n S j+T n S j+1 ≤ (maskCost p n S j+1)+(T n S j+1)
    omega
  have ht := (mask_input_budget p α).add hb
  have hc : Budget α (max 0 k) (layerTime (fun n S j => maskCost p n S j+T n S j)) :=
    ht.mono (Filter.Eventually.of_forall fun n S _ => he n S)
  exact ⟨N, max 0 k, _, hc, h₁.toLayers (by decide), h₂.toLayers (by decide), h₃.toLayers (by decide)⟩

end
end BSV2.RAM.AtResolution

