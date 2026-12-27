import BSV2.AppendixScaleFactorySliceCall

/-! The board sizes are arithmetic expressions in the input parameters.
They do not depend on either the number of hits or the contents of a bank. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {X : Type} {Γ : Gen.Emit.Frame X} {b c p d r l : ℕ} {f : Provider b}
namespace Available
variable {q : X → Call} (h : Available Γ q)
include h

theorem startAt (c : ℕ) : Quick Γ (fun x => (q x).firstAt c) :=
  h.origin.add (powQuick (h.input.add (.const 2)) (c+1))

theorem data (c : ℕ) : Quick Γ (fun x => (q x).arrayAt c) :=
  (h.startAt c).add (powQuick (h.input.add (.const 2)) (c+3))

theorem physicalDirection : Quick Γ (fun x => (direction (q x).adj (q x).rev).toNat) := by
  apply ((Quick.const 1).sub (h.adjoint.eq h.reverse)).congr
  intro x
  cases (q x).adj <;> cases (q x).rev <;> rfl

theorem polySize : Quick Γ (fun x => constSize (q x).U) :=
  h.order.add (((Quick.const 6).mul h.order).add ((Quick.const 36).mul (powQuick h.order 2)))

theorem axisRoom : Quick Γ (fun x => Axis.room (q x).U) :=
  ((Quick.const 2).add h.order).add h.polySize

theorem rowArea : Quick Γ (fun x => Grid.Clock.extent (q x).G (q x).F) :=
  ((Quick.const 3).mul h.axes).add ((Quick.const 3).mul (h.axes.mul h.stride))

theorem layerWidth : Quick Γ (fun x => Factory.width (q x).G (q x).F (q x).U) :=
  ((Quick.const 1).add (h.axes.mul h.stride)).add ((h.axes.mul h.stride).mul h.order)

theorem layerOffset : Quick Γ (fun x => offset (q x).G (q x).F (q x).N (q x).U) :=
  maxQuick ((h.volume.add (h.volume.mul h.order)).add h.axisRoom) h.rowArea

theorem reserved : Quick Γ (fun x => Grid.reserved (q x).N) :=
  ((Quick.const 9).mul h.volume).add (.const 6)

theorem layerPitch : Quick Γ (fun x => pitch (q x).G (q x).F (q x).N (q x).N (q x).U) :=
  h.layerOffset.add (maxQuick (h.volume.add (h.volume.mul h.order)) h.reserved)

theorem radixAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.radix) :=
  (h.startAt c).add h.order

theorem referenceAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).reference) :=
  (h.radixAt c).add h.axes

theorem inputAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.input) :=
  (h.referenceAt c).add (h.axes.mul h.stride)

theorem count : Quick Γ (fun x => 2*(q x).n) := (Quick.const 2).mul h.ticks

theorem mirrorAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).mirror) :=
  (h.inputAt c).add (h.count.mul h.layerWidth)

theorem lettersAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).alphabet) :=
  (h.mirrorAt c).add (h.axes.mul h.stride)

theorem switchesAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).switches) :=
  (h.lettersAt c).add h.rowArea

end Available

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice

