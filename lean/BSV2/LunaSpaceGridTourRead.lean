import BSV2.LunaSpaceGridTourDecide
import BSV2.LunaSelectGridWeightBound

/-! Read the generated scale marker once and retain it as a live register. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc src dst : X → ℕ}
variable {F : Kernel (p^(d+1))} {c h : ℕ}

namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}

theorem read_step (adj : Bool) (hl : Frozen Γ l)
    (hw : ∀ y, Γ.mem y (loc y) = scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))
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
end
end BSV2.RAM.GridRun.Job.WideJob
