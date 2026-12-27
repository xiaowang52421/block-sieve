import BSV2.GridRunInput
import BSV2.LunaReachGenericVisible

/-! A local table of ordinary pieces supplies the visible program of a
grid-run family. The original domain, including its support and size
certificates, is retained verbatim. -/
namespace BSV2.RAM.GridRun
open Polynomial AdjoinRoot Gen Tensor SparseCount
variable {p d : ℕ} (A : Domain p d)
  (field : Ext A.scope (fun x => (A.data x).Q))
  (atlas : Atlas A.scope (m:=fun x => (A.data x).G) (I:=fun x => (A.data x).I)
    (fun x => (A.data x).keys))
  (ps : ∀ x, List (Piece (A.data x).I (AdjoinRoot (A.data x).Q)))
  (tables : LocalTables atlas field ps)
  (hlen : ∀ x, (A.data x).ticks = (ps x).length)
  (htape : ∀ x, (A.data x).tape = localSchedule ps x)

noncomputable def listFamily : Family p d where
  toDomain := A
  field := field
  atlas := atlas
  visible := by
    have v := tables.visible
    have hn : (fun x => (ps x).length) = (fun x => (A.data x).ticks) :=
      funext fun x => (hlen x).symm
    have ht : localSchedule ps = (fun x => (A.data x).tape) :=
      funext fun x => (htape x).symm
    rw [hn,ht] at v
    exact v

theorem listFamily_data : (listFamily A field atlas ps tables hlen htape).data = A.data := rfl

theorem listFamily_chain (x : A.Index) :
    Tensor.chain (Sync.synchronize ((listFamily A field atlas ps tables hlen htape).data x).tape
      ((listFamily A field atlas ps tables hlen htape).data x).ticks) =
      Tensor.chain (ps x) := by
  change Tensor.chain (Sync.synchronize (A.data x).tape (A.data x).ticks) = Tensor.chain (ps x)
  funext i
  let _ : Fintype ((A.data x).I i) := (A.data x).finite i
  let _ : DecidableEq ((A.data x).I i) := (A.data x).decideEq i
  apply Matrix.mulVec_injective
  rw [Sync.synchronized_action,hlen x,htape x]
  exact Sync.pieceSchedule_run _ _

theorem listFamily_product (x : A.Index) :
    Tensor.product
      (Tensor.chain (Sync.synchronize ((listFamily A field atlas ps tables hlen htape).data x).tape
        ((listFamily A field atlas ps tables hlen htape).data x).ticks)) =
      Tensor.product (Tensor.chain (ps x)) := by
  exact congrArg Tensor.product (listFamily_chain A field atlas ps tables hlen htape x)

end BSV2.RAM.GridRun





