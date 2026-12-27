import BSV2.LunaSpaceGridHeader

/-! The fixed cold header on the running frame. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
noncomputable section
variable {p d : ℕ}

def Job.linkFrame (p d : ℕ) (b : Family p d) :
    Live b.coldFrame (Job.frame p d b) Job.key :=
  ⟨fun _ => rfl,fun _ => rfl,⟨id,fun _ _ => rfl⟩⟩

structure HeaderShape (p d : ℕ) (b : Family p d) : Prop where
  height : Frozen (Job.frame p d b) (fun x => H x.n)
  cols : Frozen (Job.frame p d b) (fun x => x.P.N)
  lines : Frozen (Job.frame p d b) (fun x => x.packs)
  rows : Frozen (Job.frame p d b) (fun x => x.P.r)
  rank : Frozen (Job.frame p d b) (fun x => x.U)
  resolution : Frozen (Job.frame p d b) (fun x => x.S)
  pos : ∀ x : Job p d b, 0<x.lanes

namespace Job
variable (b : Family p d)

theorem shape : HeaderShape p d b := by
  let v := linkFrame p d b
  have ht := (b.header_frozen 8).scope v
  have hn := (b.header_frozen 1).scope v
  have hr := (b.header_frozen 2).scope v
  have hl := (b.header_frozen 11).scope v
  have hu := (b.header_frozen 3).scope v
  exact ⟨ht,hn,hl,hr,hu,hn.mul hr,fun _ => Boundary.lanes_pos ..⟩

theorem width : Frozen (frame p d b) (fun x => x.lanes) :=
  b.lanes_frozen.scope (linkFrame p d b)

theorem bitSpace (c : ℕ) : Wide (frame p d b) (fun x => 2^(c*x.lanes)) :=
  (linkFrame p d b).wide (b.bitSpace c)

namespace WideJob

theorem input_size : Frozen (frame p d b) (fun x => x.n) :=
  (b.header_frozen 0).scope (linkFrame p d b)

theorem scale_reg : Frozen (frame p d b) (fun x => ell x.n) :=
  (b.header_frozen 9).scope (linkFrame p d b)

theorem smooth_reg : Frozen (frame p d b) (fun x => x.P.h) :=
  (b.header_frozen 7).scope (linkFrame p d b)

theorem clock_frozen : Frozen (frame p d b) (fun x => x.P.ticks) :=
  (b.header_frozen 6).scope (linkFrame p d b)

theorem axes_frozen : Frozen (frame p d b) (fun x => x.P.G) :=
  (b.header_frozen 4).scope (linkFrame p d b)

theorem height_frozen : Frozen (frame p d b) (fun x => H x.n) :=
  (shape b).height

end WideJob
end Job
end
end BSV2.RAM.GridRun
