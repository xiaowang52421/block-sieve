import BSV2.RAMMainSemantics

/-! Read the requested positions into block 10 once the reciprocal
is no longer needed. The two correction columns remain untouched. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def target (x : Job p d b) := fastMain x.space.labels (x.massVector x.F) (x.massVector x.G)

structure Computed (x : Job p d b) (w : Mem) : Prop where
  stable : Region x.n 10 x.m w
  value : Prefix.Input w x.n (block x.n 10) x.target

structure Extract (x : Job p d b) (w : Mem) : Prop where
  rows : ∃ A B C : x.Rows, x.primal (x.massVector x.F) A ∧ x.primal (x.massVector x.G) B ∧
    x.adjoint (x.product (x.readBand A) (x.readBand B)) C ∧ x.Single C w

theorem tag_end (x : Job p d b) : x.tagC+x.n.sqrt ≤ block x.n 10 :=
  x.beforeC.trans (Recovery.block_mono _ (by decide))

theorem Single.tags {x : Job p d b} {A : x.Rows} {m : Mem} (h : x.Single A m) :
    Recovery.Tags m x.n x.tagC x.wanted.label := by
  obtain ⟨_,hk⟩ := h.stable
  exact ArrayAt.left (x.prior.toStock.last x.space) hk x.tag_end

theorem extract (t : Live (frame p d b) Γ f) (hs : ∀ x, (f x).Extract (Γ.mem x)) :
    Work Γ (fun x => (f x).n.sqrt) (fun x => (f x).Computed) := by
  choose A B C ha hb hc H using fun x => (hs x).rows
  have r := RowMem.fetch (u:=C) (A:=fun x => (f x).wanted) (shape.scope t)
    ((gapAt 11).scope t) (labelsC.scope t) (invAddr.scope t) (t.wide (bitSpace _))
    (fun x => (H x).tags) (fun x => (H x).stored)
    (fun x => (f x).tag_end.trans (Nat.le_add_right ..))
    (fun _ => Recovery.gap_vec _ (by decide : 10<11))
  apply r.post
  intro x w hw
  refine ⟨(H x).stable.trans (Region.of_keeps hw.1 (Nat.le_add_right ..)),fun i hi => ?_⟩
  exact (hw.2 i hi).trans (congrArg ZMod.val (exact_main (ha x) (hb x) (hc x) i hi))

end

end BSV2.RAM.Main.Job
