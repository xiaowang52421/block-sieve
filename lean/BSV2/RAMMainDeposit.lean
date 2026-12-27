import BSV2.RAMMainShape

/-! The two masses are processed in two loops. Clearing and updating
the second destination leaves the first scattered vector intact. -/
namespace BSV2.RAM.Main
open Wave Boundary Cost Appendix.Gen.Emit
open Recovery (context block gap)
variable {b p d i : ℕ} [hp : Fact p.Prime]

namespace Job
variable [NeZero b]

def massVector (x : Job p d b) (T : ℕ → ZMod b) :=
  RowMem.reduce (p^(d+1)) (mass x.n T)

noncomputable def scattered (x : Job p d b) (T : ℕ → ZMod b) :=
  send (P:=x.P) x.given (lanes_pos (p^(d+1)) (H x.n)) (onSmall x.n (x.massVector T))

structure Entered (x : Job p d b) (m : Mem) : Prop where
  keeps : Keeps (block x.n 11) (block x.n 13-block x.n 11) x.m m
  first : RowMem.Stored m (block x.n 11) (x.scattered x.F)
  second : RowMem.Stored m (block x.n 12) (x.scattered x.G)

omit [NeZero b] in
theorem left (x : Job p d b) : x.tagA+x.n.sqrt ≤ block x.n 11 :=
  x.beforeA.trans (Recovery.block_mono _ (by decide))

theorem depositFirst :
    Work (frame p d b) (fun x => x.span + x.n.sqrt)
      (fun x w => Keeps (block x.n 11) x.span x.m w ∧
        RowMem.Stored w (block x.n 11) (x.scattered x.F)) :=
  RowMem.feed (A:=given) (F:=fun x => mass x.n x.F) shape (address (by decide : 11<14))
    labelsA (address (by decide : 1<14)) (bitSpace _)
    (fun x => x.prior.toStock.first x.space) (fun x => x.prior.massF)
    left (fun _ => Recovery.gap_vec _ (by decide))

theorem depositBoth :
    Work (frame p d b) (fun x => x.span + x.n.sqrt) Entered := by
  apply Work.chain depositFirst
  intro Y Δ f q hf
  have hw y := (hf y).1
  have ga y : Recovery.Tags (Δ.mem y) (f y).n (f y).tagA (f y).given.label :=
    ArrayAt.left ((f y).prior.toStock.first (f y).space) (hw y) (f y).left
  have gg y : Prefix.Input (Δ.mem y) (f y).n (block (f y).n 2) (mass (f y).n (f y).G) :=
    (f y).prior.massG.left (hw y) (Recovery.gap_vec _ (by decide))
  have r := RowMem.feed (A:=fun y => (f y).given) (shape.scope q)
    ((address (by decide : 12<14)).scope q) (labelsA.scope q)
    ((address (by decide : 2<14)).scope q) (q.wide (bitSpace (p^(d+1)))) ga gg
    (fun y => (f y).beforeA.trans (Recovery.block_mono _ (by decide)))
    (fun _ => Recovery.gap_vec _ (by decide))
  apply r.post
  intro y w h
  have h₁ := (Nat.add_le_add_left (f y).fits _).trans
    (Recovery.block_room (f y).n (by decide : 11<12))
  have h₂ := (Nat.add_le_add_left (f y).fits _).trans
    (Recovery.block_room (f y).n (by decide : 12<13))
  have hv := Recovery.block_mono (f y).n (by decide : 11≤12)
  have hk : Keeps (block (f y).n 12) (f y).span (Δ.mem y) w := h.1
  exact ⟨((hw y).subset le_rfl (by omega)).trans (hk.subset hv (by omega)),
    (hf y).2.left h.1 h₁,h.2⟩

end Job
end BSV2.RAM.Main
