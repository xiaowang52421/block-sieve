import BSV2.GridRunSweeps
import BSV2.GridRunMeasured
import BSV2.GridRunLogical
import BSV2.LunaRateGridPieceProof
import BSV2.LunaSectionShearPrime

/-! The choice of dense or sparse execution is made inside the command. Both directions use a fixed program independent of the grid dimensions and the array values. -/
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

variable [hp : Fact p.Prime]

theorem kernel_executes (b : Family p d) (rev : Bool) (F : Kernel (p^(d+1))) :
    Executes b rev F.exponent := by
  obtain ⟨B,c,hc,hb,hs⟩ := thresholds b F _ (pieceBound_eventually (b:=b))
  refine measured (rev:=rev) hc hb ?_
  intro Y Δ f _ W hm hd
  let M : Meter Δ (fun y => (f y).z) F c (fun _ => 0) :=
    ⟨W,fun y => hs _ (f y).size F (f y).z rfl 0 (W.layer.sparse y)⟩
  refine M.runFrom hm hd ?_
  cases rev
  · exact M.forward _ (fun y => (f y).valid)
  · exact M.reverse _

theorem shear_executes [NeZero (p^(d+1))] (b : Family p d) (rev : Bool) {α : ℝ}
    (hl : 1/2 ≤ α) (hu : α ≤ 1) (A : Bank.UniformShear (p^(d+1)) α) :
    Executes b rev α :=
  kernel_executes b rev ⟨inferInstance,α,hl,hu,A⟩

theorem prime_power_executes (b : Family p d) (rev : Bool) {α : ℝ}
    (hl : 1/2 < α) (hu : α ≤ 1) : Executes b rev α := by
  let : NeZero (p^(d+1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  obtain ⟨A⟩ := Bank.shear_primePower hp.out d hl
  exact shear_executes b rev hl.le hu A

end WideJob
end

end BSV2.RAM.GridRun.Job
