import BSV2.RAMFrontBound
import BSV2.RAMTourProject
import BSV2.LunaSectionTail
import BSV2.LunaSelectPlate
import BSV2.LunaSelectSection

/-! An interval request uses the actual matching reference. The full pass replaces the group count and width for each selected scale. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

def projectRequest (z : WideJob p d b) (loc lo hi ref : ℕ) (rev : Bool) : Request :=
  ⟨loc + (z.val.n+2)^32,lo,hi,ref,0,0,0,false,false,rev⟩

variable {lo hi ref : X → ℕ}

theorem project_request (rev : Bool)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hl : Frozen Γ loc) (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref) :
    Express Γ (fun y => projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) := by
  refine ⟨?_,ha,hb,hr,.const 0,.const 0,.const 0,.const 0,.const 0,.const rev.toNat⟩
  intro Y Δ f v
  exact (hl v).add (Slice.powQuick ((input_size (t.trans v)).add (.const 2)) 32)

variable [Fact (1<p^(d+1))]

theorem project_tail (z : WideJob p d b) (loc i r : ℕ) (rev : Bool) :
    action z (projectRequest z loc i (2*clockAt z) r rev) =
      if rev then (tailMap z i).transpose else tailMap z i :=
  action_tailMap z _ i rfl rfl

theorem project_single (z : WideJob p d b) (loc i r : ℕ)
    (hi : i < (sectionProgram z).length) :
    action z (projectRequest z loc i (i+1) r false) = (sectionStep z i hi).act :=
  (sectionStep_act z i hi).symm

theorem project_outliers (z : WideJob p d b) (loc lo hi r β : ℕ)
    (rev : Bool) (hr : r < clockAt z) :
    outliers z (projectRequest z loc lo hi r rev) β =
      SparseCount.abnormal (oddStep z r hr).plan β :=
  outliers_eq_section z _ β hr

end WideJob
end

end BSV2.RAM.Main.Job
