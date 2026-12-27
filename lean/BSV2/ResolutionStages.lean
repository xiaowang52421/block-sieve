import BSV2.LunaReachInputSProvider
import BSV2.LunaSectionInputSQuoteBudget
import BSV2.LunaScaleInputSBudget
import BSV2.LunaSpaceInputSRun
import BSV2.RAMRouteExecution
import BSV2.LunaReachKernels

/-! The layer price uses the provider's exponent, while every physical loop uses the supplied resolution. No denominator is used to reconstruct that resolution. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main Main.Job Main.Job.WideJob
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p : ℕ} [Fact p.Prime]

theorem stages_of_provider (b : ℕ) {F : Provider (p^(d+1))} (v : F.Valid)
    (ha : ∀ᶠ n in atTop, (1:ℝ)/2 ≤ F.alpha n ∧ F.alpha n ≤ 1 ∧
      F.alpha n ≤ α + 2/(H n:ℝ)) :
    Stages p d b α := by
  obtain ⟨c,N,hN⟩ := readyBill_threshold (p:=p) (d:=d) b v (ha.mono fun _ h => h.2.1)
  have s := sparseExecution p d b F
  have main (rev : Bool) (i : ℕ) (hi : i < 13) :
      MaskedLayers p d b N (quoted p d F.alpha (clockRatePower 15)) rev i := by
    intro X Γ f t hf j hj he _ hm A hd
    have fits y := hN (f y) (hf y)
    let z (y : X) : WideJob p d b := ⟨f y,(fits y).choose⟩
    have ready y : ReadyBill F c (z y) := (fits y).choose_spec
    have run := s.run (u:=z) t ready hi hj he hm hd
    refine run.mono fun y => ?_
    exact le_quoted F.alpha (f y).ok (layerBill_goal F (z y) (j y)
      (ready y).high (ready y).prime_room (ready y).alpha)
  have hc := quote_budget p d F.alpha (clockRatePower 15)
    (α:=α) (ha.mono fun _ h => ⟨h.1,h.2.2⟩)
  exact (long_of_masked hc (main false 11 (by decide)) (main false 12 (by decide))
    (main true 11 (by decide))).stages

def Staged (α : ℝ) (i : Part b) := @Stages i.val i.exponent b ⟨i.prime⟩ α

theorem staged (i : Part b) (hu : UniformKernels b α) (ha : 1/2 ≤ α) : Staged α i := by
  let : Fact i.val.Prime := ⟨i.prime⟩
  obtain ⟨F,hv,hF⟩ := inputS_provider i hu ha
  exact stages_of_provider (p:=i.val) (d:=i.exponent) b hv hF

theorem staged_strict (i : Part b) (ha : 1/2 < α) : Staged α i := by
  let : Fact i.val.Prime := ⟨i.prime⟩
  obtain ⟨F,hv,hF⟩ := inputS_adaptive i ha
  exact stages_of_provider (p:=i.val) (d:=i.exponent) b hv hF

end BSV2.RAM.AtResolution
