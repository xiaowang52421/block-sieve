import BSV2.LunaReachBranchRun
import BSV2.LunaRateReadyThreshold
import BSV2.LunaSpaceLayerTimeGoal
import BSV2.LunaSectionQuoteJob
import BSV2.LunaSectionQuoteProfile
import BSV2.RAMLongSupport

/-! Convert the uniform physical execution to the three priced layer kernels. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM Filter
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {F : Provider (p^(d+1))}

private theorem layer_le_quoted (z : WideJob p d b) {c N j : ℕ}
    (r : ReadyBill F c z) (h : Allowed F.denominator N z.val) :
    layerBill F z j ≤ quoted p d F.denominator (clockRatePower 15) z.val.n j := by
  apply le_quoted (k:=clockRatePower 15) z.val h
  exact layerBill_goal F z j r.high r.prime_room r.alpha

theorem SparseExecution.kernels (s : SparseExecution p d b F) (v : F.Valid)
    (ha : ∀ᶠ n : ℕ in atTop, F.alpha n ≤ 1) : Job.Kernels p d b F.denominator := by
  obtain ⟨c,N,hN⟩ := readyBill_threshold (p:=p) (d:=d) b v ha
  have main (rev : Bool) (i : ℕ) (hi : i < 13) :
      MaskedLayers p d b F.denominator N (quoted p d F.denominator (clockRatePower 15)) rev i := by
    intro X Γ f t hf j hj he _ hm A hd
    have fits y := hN (f y) (hf y).2
    let z (y : X) : WideJob p d b := ⟨f y,(fits y).choose⟩
    have ready y : ReadyBill F c (z y) := (fits y).choose_spec
    have run := s.run (u:=z) t ready hi hj he hm hd
    refine run.mono fun y => ?_
    exact layer_le_quoted (z y) (ready y) (hf y)
  exact ⟨N,clockRatePower 15,quoted p d F.denominator (clockRatePower 15),profiled_quoted,
    main false 11 (by decide),main false 12 (by decide),main true 11 (by decide)⟩

end
end BSV2.RAM.Main.Job.WideJob


