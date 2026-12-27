import BSV2.LunaScaleVDenseRouteFind
import BSV2.LunaSpaceVDenseRunPage
import BSV2.LunaScaleVDenseLedgerFull

/-! Wiring semantics for the compressed block schedule. The only inputs to the decoder are numeric parameters, addresses and emitted words. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Bank
variable {b G K v t o k N V : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Layout I} {m : RAM.Mem} {α : ℝ}
noncomputable section

def readSlot (m : Mem) (o r : ℕ) (x : Fin V → ZMod b) :=
  (inputAt V m o r).elim 0 x

def inBlock (k : ℕ) (m : Mem) (o d : ℕ) (x : Fin V → ZMod b) (i : Fin (2^k)) :=
  readSlot m o (d+i.val) x

def readBlock (b v K k : ℕ) (m : Mem) (t o d r : ℕ) (x : Fin V → ZMod b) :=
  if hr : r-d < 2^k then
    Listed.runPage b v K k m t (inBlock k m o d x) ⟨r-d,hr⟩
  else 0

def dispatch (b v K N : ℕ) (m : Mem) (t o : ℕ) (x : Fin V → ZMod b) (i : Fin V) :=
  let r := routeWord m o i.val
  (blockAt N m o r).elim 0 (fun j =>
    readBlock b v K (m (widthAt o N+j)) m t o (m (offsetAt o N+j)) r x)

theorem readSlot_block (h : Ledger D m o) (p : Blocks D) (x : Fin D.V → ZMod b) :
    readSlot m o (offsetWord D m o (total I) p.1.val+p.2.val) x =
      x (D.index (blockSite D p)) := by
  rw [← blockSite_route h p,readSlot,inputAt_route h]
  rfl

theorem inBlock_eq (h : Ledger D m o) (j : Fin D.M) (x : Fin D.V → ZMod b) :
    inBlock (dim D.pairs (tagAt D j)) m o (offsetWord D m o (total I) j.val) x =
      fun i => x (D.index (blockSite D ⟨j,i⟩)) := by
  funext i
  exact readSlot_block h ⟨j,i⟩ x

theorem dispatch_block (h : Ledger D m o) (p : Blocks D) (x : Fin D.V → ZMod b) :
    dispatch b v K (total I) m t o x (D.index (blockSite D p)) =
      Listed.runPage b v K (dim D.pairs (tagAt D p.1)) m t
        (fun i => x (D.index (blockSite D ⟨p.1,i⟩))) p.2 := by
  have he : m (widthAt o (total I)+p.1.val) = dim D.pairs (tagAt D p.1) :=
    dimWord_eq h p.1
  simp only [dispatch,blockAt_route h p,Option.elim_some,he]
  rw [blockSite_route h p]
  change readBlock _ _ _ _ _ _ _ (offsetWord D m o (total I) p.1.val) _ _ = _
  simp only [readBlock,Nat.add_sub_cancel_left,dite_eq_left p.2.isLt,inBlock_eq h]

end

end BSV2.Appendix.Gen.Emit.Grid.LedgerView
