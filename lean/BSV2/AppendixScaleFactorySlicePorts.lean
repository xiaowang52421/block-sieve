import BSV2.AppendixScaleFactorySliceGeometry

/-! All entry addresses are computed by fixed RAM operands. The only
foreign state inspected by these operands is the caller's Quick input. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {X : Type} {Γ : Gen.Emit.Frame X} {b c p d r l : ℕ} {f : Provider b}
namespace Available
variable {q : X → Call} (h : Available Γ q)
include h

theorem gateAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.gate) :=
  (h.switchesAt c).add h.axes

theorem maskAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.mask) :=
  (h.switchesAt c).add ((Quick.const 2).mul h.axes)

theorem invAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.inv) :=
  (h.maskAt c).add h.volume

theorem rankAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.rank) :=
  (h.invAt c).add h.order

theorem directoryAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.directory) :=
  (h.rankAt c).add (((Quick.const 2).mul h.volume).add (.const 1))

theorem tablesAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).ports.tables) :=
  (h.directoryAt c).add (h.count.mul (.const 3))

theorem compactAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).data) :=
  (h.tablesAt c).add (h.count.mul h.layerPitch)

theorem tempAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).temp) :=
  (h.compactAt c).add (h.groups.mul (h.volume.mul h.order))

theorem ledgerAt (c : ℕ) : Quick Γ (fun x => ((q x).layout c).gate) :=
  (h.tempAt c).add (h.order.mul h.volume)

theorem stagingAt (c : ℕ) : Quick Γ (fun x => (q x).staging c) :=
  maxQuick ((h.tempAt c).add ((h.volume.mul h.order).add h.polySize))
    (((h.ledgerAt c).add h.volume).add h.resolution)

theorem args (c : ℕ) : RAM.Ports Γ (fun x => (q x).args c) := by
  exact .cons h.order (.cons h.lanes (.cons (h.invAt c) 
    (.cons (h.startAt c) (.cons h.origin (.cons (h.directoryAt c) 
    (.cons h.count (.cons (h.compactAt c) (.cons (h.tempAt c) 
    (.cons (h.ledgerAt c) (.cons h.physicalDirection (.cons h.groups 
    (.cons h.axes (.cons h.stride (.cons h.volume 
    (.cons (h.radixAt c) (.cons (h.gateAt c) (.cons (h.rankAt c) 
    (.cons (h.maskAt c) (.cons (h.inputAt c) (.cons (h.tablesAt c) 
    (.cons h.layerWidth (.cons h.layerOffset (.cons h.reserved 
    (.cons (h.referenceAt c) (.cons (h.mirrorAt c) (.cons (h.lettersAt c) 
    (.cons (h.switchesAt c) (.cons h.width (.cons h.index 
    (.cons h.level (.cons h.negative (.cons (h.stagingAt c) 
    (.cons h.adjoint (.cons (h.data c) (.cons h.resolution 
    .nil)))))))))))))))))))))))))))))))))))

end Available

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice

