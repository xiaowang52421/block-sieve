import BSV2.LunaScaleVDenseLedgerRoute
import BSV2.LunaSpaceVDenseGlobal

/-! The ledger's serial order gives the cube enumeration used by the stack. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView

open Finset Tensor SparseCount
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] {D : Layout I} {m : RAM.Mem} {o : ℕ}

noncomputable section

def tagAt (D : Layout I) (j : Fin D.M) : Tags D.pairs := (nodeAt D j).val

theorem tagAt_injective (D : Layout I) : Function.Injective (tagAt D) := by
  intro i j h
  have hn : nodeAt D i = nodeAt D j := Subtype.ext h
  exact (serial_nodeAt D i).symm.trans ((congrArg D.serial hn).trans (serial_nodeAt D j))

theorem tagAt_range (D : Layout I) (z : Tags D.pairs) :
    z ∈ Set.range (tagAt D) ↔ z ∈ D.tags := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (nodeAt D j).property
  · intro hz
    exact ⟨D.serial ⟨z,hz⟩,congrArg Subtype.val (nodeAt_serial D ⟨z,hz⟩)⟩

abbrev Blocks (D : Layout I) := Σ j : Fin D.M, Fin (2^dim D.pairs (tagAt D j))

def blockSite (D : Layout I) (q : Blocks D) : D.Site :=
  D.site (nodeAt D q.1) ((localCode D.pairs (tagAt D q.1)).symm q.2)

theorem blockSite_dest (D : Layout I) (q : Blocks D) :
    Listed.dest D.pairs (tagAt D) q = (blockSite D q).val := rfl

theorem blockSite_pack (h : Ledger D m o) (q : Blocks D) :
    (D.pack (blockSite D q)).val = offsetWord D m o (total I) q.1.val + q.2.val := by
  have he (z : D.Node) (r : Fin (2^dim D.pairs z.val)) :
      (D.pack (D.site z ((localCode D.pairs z.val).symm r))).val =
        D.offset z.val + r.val := by
    rw [D.pack_site,Equiv.apply_symm_apply]
  calc
    _ = D.offset (nodeAt D q.1).val + q.2.val := he (nodeAt D q.1) q.2
    _ = _ := by rw [offsetWord_eq h]

theorem blockSite_route (h : Ledger D m o) (q : Blocks D) :
    routeWord m o (D.index (blockSite D q)).val =
      offsetWord D m o (total I) q.1.val + q.2.val := by
  rw [routeWord_eq h,blockSite_pack h]

theorem blockSite_bijective (D : Layout I) : Function.Bijective (blockSite D) := by
  constructor
  · rintro ⟨i,r⟩ ⟨j,s⟩ he
    have he' : (⟨tagAt D i,(localCode D.pairs (tagAt D i)).symm r⟩ :
        Σ z : Tags D.pairs, Bits D.pairs z) =
        ⟨tagAt D j,(localCode D.pairs (tagAt D j)).symm s⟩ := by
      apply (cubes D.pairs).symm.injective
      exact congrArg Subtype.val he
    have hij : i=j := tagAt_injective D (congrArg Sigma.fst he')
    subst j
    have hrs : r=s := (localCode D.pairs (tagAt D i)).symm.injective
      (eq_of_heq (Sigma.mk.inj_iff.mp he').2)
    subst s
    rfl
  · intro x
    have hx : (cubes D.pairs x.val).1 ∈ Set.range (tagAt D) :=
      ⟨D.serial (D.node x),by rw [tagAt,nodeAt_serial];rfl⟩
    obtain ⟨q,hq⟩ := Listed.dest_covers D.pairs (tagAt D) hx
    exact ⟨q,Subtype.ext hq⟩

theorem tagAt_selected (D : Layout I) (x : Address I) :
    (cubes D.pairs x).1 ∈ Set.range (tagAt D) ↔ x ∈ D.selected := by
  rw [tagAt_range]
  constructor
  · intro hx
    have hy : SparseCount.decode D.pairs (cubes D.pairs x).1 (cubes D.pairs x).2 ∈ D.selected :=
      (D.whole _ _ _).mp ((keep_iff _).mp hx)
    change (cubes D.pairs).symm (cubes D.pairs x) ∈ D.selected at hy
    rwa [Equiv.symm_apply_apply] at hy
  · exact D.tag_of_site x

theorem globalAction_site (D : Layout I) {b : ℕ} (v : Address I → ZMod b)
    (x : D.Site) :
    Listed.globalAction D.pairs (tagAt D) v x.val =
      onCube D.pairs (D.node x).val
        (fun t => v (SparseCount.decode D.pairs (D.node x).val t))
        (cubes D.pairs x.val).2 := by
  have hx := (tagAt_selected D x.val).mpr x.property
  simp only [Listed.globalAction,hx,ite_true]
  rfl

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
