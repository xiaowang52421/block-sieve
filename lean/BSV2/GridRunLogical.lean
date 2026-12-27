import BSV2.GridRunImage
import BSV2.GridRunProgram
import BSV2.LunaRateGridPaper

/-! Each logical plate has a concrete memory image. Every requested lane of the computed product is recovered, including the last incomplete group. -/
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

def returns (z : WideJob p d b) (rev : Bool) (D : Arrays z) (w : Mem) : Prop :=
  ∀ (i : Fin z.val.P.r) (o : Site z), (rev = false ∨ o.1 ∈ z.val.P.support) →
    ∀ a : ZMod (p^(d+1)), (w (wordAddress z (resultSlot rev) i o)).testBit
      (a.val*z.val.lanes+(laneIndex z i).val) = true ↔ (productMap z rev).mulVec (D i) o = a

def InputRun (z : WideJob p d b) (rev : Bool) (D : Arrays z) (q : Cmd) (c : ℕ) (R : ℝ) : Prop :=
  ∃ (T : ℕ) (m : Mem),
    Cmd.Runs (imageOf z (compact z D)) z.val.P.regs (2^wordBits z.val.n c-1) T m q ∧
    returns z rev D m ∧ (T:ℝ) ≤ R

theorem Executes.arrays [Fact p.Prime] {α : ℝ} {rev : Bool} (h : Executes b rev α) :
    ∃ (q : Cmd) (c B k C : ℕ), 0<c ∧
      ∀ (z : WideJob p d b) (D : Arrays z), B ≤ z.val.n → supported z rev D →
        InputRun z rev D q c (C * paperTime α k z) := by
  obtain ⟨q,c,B,k,C,hc,_,run⟩ := h
  refine ⟨q,c,B,k,C,hc,?_⟩
  intro z D hn hd
  let y := loadAt z (compact z D)
  let : NeZero (p^(d+1)) := ⟨(show 0 < p^(d+1) from lt_of_lt_of_le (by decide) (Job.two p d)).ne'⟩
  obtain ⟨T,w,hw,ans,ht⟩ := run y (compact z D) hn (input_compact hd)
    (image_flags z _ rev) (image_groups z _)
  have ho : Outcome z rev (compact z D) w := ans
  exact ⟨T,w,hw,ho.word,ht⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
