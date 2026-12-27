import BSV2.GridRunCoordinates

/-! A canonical input memory for every logical array. All locations other than the supplied bitmap and packed input are zero. -/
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

open RowMem

def entry (z : WideJob p d b) (D : Plate z) (i : Fin (extent z)) :=
  let w : Fin (z.val.packs*(points z*rankAt z)) := i
  D w.divNat ((code z).symm w.modNat.divNat,w.modNat.modNat)

def imageOf (z : WideJob p d b) (D : Plate z) : Mem := fun a =>
  if h : a < points z then
    if (⟨a,h⟩ : Fin (points z)) ∈ z.val.support false 0 then 1 else 0
  else if h : slotAt z 0 ≤ a ∧ a-slotAt z 0 < extent z then
    Planes.encode (entry z D ⟨a-slotAt z 0,h.2⟩)
  else 0

theorem image_flags (z : WideJob p d b) (D : Plate z) (rev : Bool) :
    z.val.Mask rev 0 0 (imageOf z D) := by
  intro i
  rw [zero_add,imageOf,dite_eq_left i.isLt]
  rfl

theorem image_entry (z : WideJob p d b) (D : Plate z) (k : Fin (extent z)) :
    imageOf z D (slotAt z 0 + k.val) = Planes.encode (entry z D k) := by
  have h₀ : points z ≤ slotAt z 0 := (above z).trans ((Nat.le_succ _).trans (baseAt_le_slotAt z 0))
  have h₁ : ¬ slotAt z 0 + k.val < points z := by omega
  have h₂ : slotAt z 0 ≤ slotAt z 0 + k.val ∧ slotAt z 0 + k.val - slotAt z 0 < extent z :=
    ⟨Nat.le_add_right ..,by simpa only [Nat.add_sub_cancel_left] using k.isLt⟩
  rw [imageOf,dite_eq_right h₁,dite_eq_left h₂]
  exact congrArg (fun j => Planes.encode (entry z D j)) (Fin.ext (Nat.add_sub_cancel_left ..))

theorem image_groups [NeZero (p^(d+1))] (z : WideJob p d b) (D : Plate z) :
    Groups (code z) (imageOf z D) (slotAt z 0) D := by
  intro g x l
  let t := digit (code z x) l
  let k := digit g t
  have ha : slotAt z 0 + g.val*(points z*rankAt z) + (code z x).val*rankAt z+l.val =
      slotAt z 0 + k.val := by
    dsimp only [k,t,digit]
    simp only [Nat.add_assoc]
  have he : entry z D k = D g (x,l) := by
    dsimp only [entry,k]
    rw [(digit_split g t).1,(digit_split g t).2,(digit_split (code z x) l).1,
      (digit_split (code z x) l).2,Equiv.symm_apply_apply]
  change Rep (D g (x,l)) (imageOf z D (slotAt z 0 + g.val*(points z*rankAt z) +
    (code z x).val*rankAt z+l.val))
  rw [ha,image_entry z D k,he]
  exact Planes.encode_rep _

def loadAt (z : WideJob p d b) (D : Plate z) : WideJob p d b :=
  ⟨⟨z.val.key,imageOf z D⟩,z.property⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
