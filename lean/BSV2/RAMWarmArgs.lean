import BSV2.RAMWarmCount

/-! Compute all scalar inputs of the full call from the live registers and
the generated axis count, including the actual extension degree. -/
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

def strideAt (z : WideJob p d b) := Bundle.Kit.stride (z.val.L+1) z.val.P.N
def clockAt (z : WideJob p d b) := 186*tickCount z.val.n
abbrev rankAt (z : WideJob p d b) := (Seed.lifted p d z.val.L).natDegree

def call (z : WideJob p d b) (rev : Bool) : Slice.Call :=
  ⟨z.val.n,z.val.S,baseAt z,z.val.lanes,axes z,strideAt z,points z,rankAt z,clockAt z,
    z.val.packs,axes z,0,false,false,rev⟩

theorem clock_frozen : Frozen (frame p d b) (fun x => 186*tickCount x.n) := by
  intro Y Δ f t
  exact (Quick.const 186).mul (((Quick.const 1920).mul
    ((Slice.powQuick (scale_reg t) 3).add (.const 1))).add (.const 489))

theorem available (rev : Bool) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (h : ∀ y, Γ.mem y (countAt (u y))=axes (u y)) :
    Slice.Available Γ (fun y => call (u y) rev) := by
  have g := count_read (u:=u) t h
  exact ⟨input_size t,shape.resolution t,origin t,width t,g,
    (Slice.powQuick ((smooth_reg t).add (.const 1)) 6).min (shape.cols t),
    (point_count (u:=u) t).num,(shape.rank t).congr fun y => rank_shift (u y),
    clock_frozen t,shape.lines t,g,.const 0,scale_reg t,.const 0,.const 0,.const rev.toNat⟩

end WideJob
end

end BSV2.RAM.Main.Job
