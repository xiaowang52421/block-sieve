import BSV2.RAMWarmInstall
import BSV2.RAMWarmExecute

/-! Prepare and feed a whole layer without any preloaded advice or a clean
scratch assumption. No data from neighboring layers is overwritten. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}

variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}
variable [Fact (1<p^(d+1))]

theorem feed (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hq : ∀ y, Capacity F c h (u y))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => (u y).val.cold h+(u y).val.layerSize) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧ Header c (u y) w ∧
      Groups (code (u y)) w (arrayPos c (u y)) (input (u y) rev (j y) (A y))) := by
  refine (board_run (u:=u) (j:=j) h c t hm).seq (S:=fun y => (u y).val.layerSize) ?_
  intro Y Δ g v hw
  let f y := u (g y)
  have load' := load (u:=f) (A:=fun y => A (g y)) (t.trans v) hi (hj.scope v)
    (fun y => he (g y)) (tables.scope (t.trans v)) (array_fast (u:=f) c (t.trans v))
    (fun y => usable c (f y)) (fun y => (hw y).1.paths) (fun y => (hw y).1.flags)
    (fun y => (hd _).scratch hi (he _) (hw y).1.work)
  refine load'.post ?_
  intro y w hv
  have k := split c (f y)
  exact ⟨(hw y).1.advance hv.1 (k.1.trans k.2),(hw y).2.left (hq _) hv.1,hv.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
