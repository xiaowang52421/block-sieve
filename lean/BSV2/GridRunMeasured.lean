import BSV2.GridRunBranch
import BSV2.LunaRateGridBillBound

/-! Lift the selected branch cost to an input-independent word constant and logarithmic exponent. The test and all command overhead are included. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)

variable [Fact p.Prime]
open Filter

theorem measured {rev : Bool} {B c : ℕ} {F : Kernel (p^(d+1))}
    (hc : ∀ z : WideJob p d b, B ≤ z.val.n → Ready F c z)
    (hb : ∀ n, B ≤ n → slotBits (p^(d+1)) ≤ ell n)
    (hs : LongBranch (callFrame b rev B) (fun y => y.z) F c rev (fun y => y.D)) :
    Executes b rev F.exponent := by
  let : Fact (1<p^(d+1)) := ⟨Job.two p d⟩
  have go := choose_result (u:=fun y : Instance b rev B => y.z) (A:=fun y => y.D)
    (callLive b rev B) rev (fun y => hc _ y.size) (fun y => y.flags) (fun y => y.packed) hs
  refine finish_work (K:=202) (k:=2*(b.D+8)+SparseCount.exponent (chargeExponent b) b.D)
    go ?_
  intro y
  have he : 16000 ≤ ell y.z.val.n := y.z.val.size.large
  exact quote_layer (j:=0) (F:=F) (by omega) (hb _ y.size)
    (by simpa using layerBill_layerUnit_pow F y.z 0 (hc _ y.size).bands)

omit [Fact p.Prime] in
theorem thresholds (b : Family p d) (F : Kernel (p^(d+1)))
    (P : ℕ → Prop) (hp : ∀ᶠ n in atTop, P n) :
    ∃ B c, (∀ z : WideJob p d b, B ≤ z.val.n → Ready F c z) ∧
      (∀ n, B ≤ n → slotBits (p^(d+1)) ≤ ell n) ∧ (∀ n, B ≤ n → P n) := by
  obtain ⟨c,hc⟩ := ready_eventually F b
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hc.and
    ((ell_to_top.eventually (eventually_ge_atTop (slotBits (p^(d+1))))).and hp))
  exact ⟨B,c,fun z h => (hB _ h).1 z rfl,fun _ h => (hB _ h).2.1,fun _ h => (hB _ h).2.2⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
