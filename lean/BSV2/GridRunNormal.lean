import BSV2.LunaReachGridAllowance
import BSV2.LunaScaleGridNormal
import BSV2.LunaSectionGridPlateBuffer

/-! Perform the numerical action of the selected step on the physical packed words. -/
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}

variable {D A₀ : ∀ y, Plate (u y)} {s src dst loc addr : X → ℕ}
variable {U : ∀ y, Finset (AddressAt (u y))}
variable [Fact p.Prime] [Fact (1<p^(d+1))]

theorem Round.normal (L : Round Γ u j s) (adj : Bool)
    (E : EdgeSpace Γ u src dst loc D) (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U)
    (old : ∀ i, Groups (code (u i)) (Γ.mem i) (dst i) (A₀ i)) :
    Scaled Γ (fun i => limit (u i).val.n) (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i w => Updating (u i) (dst i) (loc i)
        (A₀ i + normalPlate adj (u i) (sectionStep (u i) (j i) (L.valid i)).plan (s i) (sectionStep (u i) (j i) (L.valid i)).act (U i) (D i)) (Γ.mem i) w) := by
  refine L.dispatch ?_
  intro Y Δ f v N
  have spare := show ∀ i, Commit (loc (f i)) (dst (f i)) (extent (u (f i))) (Γ.mem (f i)) (Δ.mem i) from
    fun i => by rw [v.memory]; exact Commit.refl _ _ _ _
  have A := E.scope v.live spare
  unfold scheduled at N
  have h := A.normal adj N (F.scope v.live spare)
  refine (h.apply (A₀:=fun i => A₀ (f i)) (fun i => by rw [v.memory];exact old _)).post ?_
  intro i w hw
  rw [v.memory] at hw
  exact hw

variable {i : X → ℕ} {rev : Bool}

namespace SparseLayer
variable (L : SparseLayer Γ u F j)
include L

theorem addNormal (adj : Bool) (hi : Frozen Γ i)
    (h : ∀ y, i y < (sectionProgram (u y)).length) (E : EdgeSpace Γ u src dst loc D)
    (fb : Bitmap Γ u addr dst (fun y => extent (u y)) loc
      (fun y => frontier (u y) rev (j y) (i y)))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => allowanceAt F (u y) rev (j y) (i y))
      (fun y w => Updating (u y) (dst y) (loc y)
        (A₀ y + normalPlate adj (u y) (sectionStep (u y) (i y) (h y)).plan (betaJ (u y) (j y))
          (sectionStep (u y) (i y) (h y)).act (frontier (u y) rev (j y) (i y)) (D y)) (Γ.mem y) w) := by
  exact visitsAt_work L.sparse h ((L.atIndex hi h).normal adj E fb old)

theorem writeNormal (adj : Bool) (hi : Frozen Γ i)
    (h : ∀ y, i y < (sectionProgram (u y)).length) (E : EdgeSpace Γ u src dst loc D)
    (fb : Bitmap Γ u addr dst (fun y => extent (u y)) loc
      (fun y => frontier (u y) rev (j y) (i y))) :
    Work Γ (fun y => extent (u y) + allowanceAt F (u y) rev (j y) (i y))
      (fun y w => Updating (u y) (dst y) (loc y)
        (normalPlate adj (u y) (sectionStep (u y) (i y) (h y)).plan (betaJ (u y) (j y))
          (sectionStep (u y) (i y) (h y)).act (frontier (u y) rev (j y) (i y)) (D y)) (Γ.mem y) w) := by
  refine (zero_plate (u:=u) E.live E.write).seq
    (S:=fun y => allowanceAt F (u y) rev (j y) (i y)) ?_
  intro Y Δ f t H
  have hc y : Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y) :=
    ⟨_,⟨0,Keeps.refl _ _ _⟩,(H y).1⟩
  have step := (L.scope t).addNormal (i:=fun y => i (f y)) (A₀:=fun _ => 0)
    adj (hi.scope t) (fun y => h (f y)) (E.scope t hc) (fb.scope t hc) (fun y => (H y).2)
  refine step.post ?_
  intro y w hw
  rw [zero_add] at hw
  exact ⟨(hc y).trans hw.1,hw.2⟩

end SparseLayer

end WideJob
end

end BSV2.RAM.GridRun.Job
