import BSV2.RAMTourDecide
import BSV2.LunaScaleBound

/-! Read the generated marker once and bind it as a persistent register before scratch is reused. -/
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
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}
  {adj : Bool}

theorem read_step (adj : Bool) (hl : Frozen Γ l)
    (hw : ∀ y, Γ.mem y (loc y) =
      scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => stepFee F h (u y) (q y) (s y) (l y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + stepValue (u y) (q y) (s y) adj (D y) (l y))) := by
  let a y := scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)
  have hb : Wide Γ a := scaleWeight_wide (u:=u) (l:=l) (s:=s) T.live
  have hv : Quick Γ a := T.address.num.read hw hb
  let t := (Γ.extend a).live
  have k : Frozen (Γ.push a) a := Frozen.reg 0 hb fun _ => rfl
  refine Work.save hv ?_
  exact (T.scope t).decide_step (D:=D) (A₀:=A₀) adj (hl.scope t) k prior input old

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
