import BSV2.LunaRateReady

/-! A single cutoff supplies every condition of the live bill. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Filter
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime]
noncomputable section

theorem readyBill_threshold (b : ℕ) {F : Provider (p^(d+1))} (v : F.Valid)
    (hα : ∀ᶠ n : ℕ in atTop, F.alpha n ≤ 1) :
    ∃ c N, ∀ x : Job p d b, N ≤ x.n → ∃ h, ReadyBill F c (⟨x,h⟩ : WideJob p d b) := by
  obtain ⟨c,C,hC⟩ := tempAt_capacity (p:=p) (d:=d) (b:=b) F v
  obtain ⟨B₁,h₁⟩ := eventually_atTop.1 pieceBound_eventually
  obtain ⟨B₂,h₂⟩ := eventually_atTop.1 (Cost.ell_to_top.eventually
    (eventually_ge_atTop (max 16000 (Boundary.slotBits (p^(d+1))))))
  obtain ⟨B₃,h₃⟩ := eventually_atTop.1 hα
  obtain ⟨B₄,h₄⟩ := eventually_atTop.1 (enough_frequencies 3)
  refine ⟨c,max C (max B₁ (max B₂ (max B₃ B₄))),fun x hx => ?_⟩
  have hc : C ≤ x.n := by omega
  have h₁' : B₁ ≤ x.n := by omega
  have h₂' : B₂ ≤ x.n := by omega
  have h₃' : B₃ ≤ x.n := by omega
  have h₄' : B₄ ≤ x.n := by omega
  have e : FitsGrid x := h₄ _ h₄' _ _ _ _ x.design x.ok.resolution x.ok.smooth
  let z : WideJob p d b := ⟨x,e⟩
  have hh := h₂ _ h₂'
  have ha := h₃ _ h₃'
  have hcap := hC z hc
  refine ⟨e,⟨?_,?_,ha,hcap.1,hcap.2,?_⟩⟩
  · exact (le_max_right ..).trans hh
  · exact (le_max_left ..).trans hh
  · intro j hj
    exact h₁ _ h₁' F z rfl j ha hj

end
end BSV2.RAM.Main.Job.WideJob
