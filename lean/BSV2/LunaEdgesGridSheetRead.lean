import BSV2.LunaEdgesGridSheetFlat
import BSV2.LunaReachGridInstall
import BSV2.RAMBatchMemory

/-! Read the indexed sheet after writes above the direction tables and sheet. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
variable {k : ∀ x, Fin (points (u x))}
variable {z : WideJob p d b} {v : Request} {β i : ℕ} {m w : Mem} {a g' len : ℕ}

theorem AtScale.Stored.retain {e : AtScale z v β i} (h : e.Stored a m)
    (hk : Keeps g' len m w) (hg : a+sheetSize z v β ≤ g') : e.Stored a w := by
  intro j k
  have he : j.val*spanSize z v β+(placeKey z v β k).val < sheetSize z v β := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ j.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (placeKey z v β k).isLt _
  exact (hk _ (.inl ((Nat.add_lt_add_left he a).trans_le hg))).trans (h j k)

theorem AtScale.ticket_le (e : AtScale z v β i) (x : AddressAt z) (k : Place z v β) :
    e.ticket x k ≤ p^(d+1) := by
  unfold ticket
  split
  · exact ZMod.val_lt _
  exact Nat.zero_le _

structure Sizes (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request) (s : X → ℕ) : Prop where
  rows : Frozen Γ (fun x => blockCount (u x) (q x) (s x))
  slots : Frozen Γ (fun x => samples (u x) (q x))
  rank : Frozen Γ (fun x => aux (u x) (q x))

namespace Sizes

theorem scope (h : Sizes Γ u q s) (t : Live Γ Δ g) :
    Sizes Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y)) :=
  ⟨h.rows.scope t,h.slots.scope t,h.rank.scope t⟩

theorem span (h : Sizes Γ u q s) :
    Frozen Γ (fun x => spanSize (u x) (q x) (s x)) :=
  h.rows.mul (h.slots.mul h.rank)

end Sizes

theorem read_ticket (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Quick Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ck : Quick Γ (fun y => (k y).val))
    {w : ∀ y, Place (u y) (q y) (s y)}
    (cw : Quick Γ (fun y => (placeKey (u y) (q y) (s y) (w y)).val)) :
    Quick Γ (fun y => (e y).ticket ((code (u y)).symm (k y)) (w y)) := by
  have hc : Quick Γ (fun y => tableAt (u y) + points (u y)) := (tables.add tables) t
  have cr := AddrTable.read (e:=fun y => (chart (u y)).symm) (i:=k)
    hc (tables t).wide ck (fun y => (path y).2)
  apply (ha.add ((cr.mul hs.span.num).add cw)).read _ ((Bound.const (p^(d+1))).mono
    fun y => (e y).ticket_le _ _)
  intro y
  have b' := tab y ((chart (u y)).symm (k y)) (w y)
  rw [unchart] at b'
  exact b'

end
end BSV2.RAM.GridRun.Job.WideJob





