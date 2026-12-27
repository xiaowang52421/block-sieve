import BSV2.LunaScaleVDenseLedger

/-! The route column is a permutation from site order to packed order. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView

open Finset Tensor SparseCount
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] {D : Layout I} {m : RAM.Mem} {o N : ℕ}

noncomputable section

def siteIndex (D : Layout I) : D.Site ≃ Fin D.V :=
  Equiv.ofBijective D.index D.index_bijective

def sitePack (D : Layout I) : D.Site ≃ Fin D.V :=
  Equiv.ofBijective D.pack D.pack_bijective

def route (h : Ledger D m o) (i : Fin D.V) : Fin D.V :=
  ⟨routeWord m o i.val, by
    obtain ⟨x,hx⟩ := D.index_bijective.2 i
    rw [← hx]
    exact (routeWord_eq h x).trans_lt (D.pack x).isLt⟩

theorem route_index (h : Ledger D m o) (x : D.Site) :
    route h (D.index x) = D.pack x := Fin.ext (routeWord_eq h x)

theorem route_bijective (h : Ledger D m o) : Function.Bijective (route h) := by
  refine ⟨?_,?_⟩
  · intro i j he
    obtain ⟨x,rfl⟩ := D.index_bijective.2 i
    obtain ⟨y,rfl⟩ := D.index_bijective.2 j
    rw [route_index,route_index] at he
    exact congrArg D.index (D.pack_bijective.1 he)
  · intro j
    obtain ⟨x,hx⟩ := D.pack_bijective.2 j
    exact ⟨D.index x,(route_index h x).trans hx⟩

def routeGather {R : Type} [AddCommMonoid R] (r : Fin N → Fin N)
    (v : Fin N → R) (j : Fin N) : R :=
  ∑ i, if r i=j then v i else 0

def routeScatter {R : Type} (r : Fin N → Fin N) (v : Fin N → R) (i : Fin N) :=
  v (r i)

theorem gather_at {R : Type} [AddCommMonoid R] {r : Fin N → Fin N}
    (hr : Function.Injective r) (v : Fin N → R) (i : Fin N) :
    routeGather r v (r i) = v i := by
  unfold routeGather
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    have he : r j ≠ r i := fun he => hj (hr he)
    simp only [he,ite_false]
  · simp

theorem scatter_gather {R : Type} [AddCommMonoid R] {r : Fin N → Fin N}
    (hr : Function.Injective r) (v : Fin N → R) :
    routeScatter r (routeGather r v) = v :=
  funext (gather_at hr v)

theorem gather_scatter {R : Type} [AddCommMonoid R] {r : Fin N → Fin N}
    (hr : Function.Bijective r) (v : Fin N → R) :
    routeGather r (routeScatter r v) = v := by
  funext j
  obtain ⟨i,rfl⟩ := hr.2 j
  exact gather_at hr.1 _ i

/-- The physical route realizes the permutation specified by Layout.pack. -/
theorem gather_layout {R : Type} [AddCommMonoid R] (h : Ledger D m o) (v : D.Site → R) :
    routeGather (route h) (fun i => v ((siteIndex D).symm i)) =
      fun j => v ((sitePack D).symm j) := by
  funext j
  obtain ⟨x,rfl⟩ := D.pack_bijective.2 j
  have he := gather_at (route_bijective h).1 (fun i => v ((siteIndex D).symm i)) (D.index x)
  rw [route_index] at he
  calc
    _ = v ((siteIndex D).symm (D.index x)) := he
    _ = v x := by change v ((siteIndex D).symm (siteIndex D x)) = _; rw [Equiv.symm_apply_apply]
    _ = _ := by change v x = v ((sitePack D).symm (sitePack D x)); rw [Equiv.symm_apply_apply]

theorem scatter_layout {R : Type} (h : Ledger D m o) (v : D.Site → R) :
    routeScatter (route h) (fun j => v ((sitePack D).symm j)) =
      fun i => v ((siteIndex D).symm i) := by
  funext i
  obtain ⟨x,rfl⟩ := D.index_bijective.2 i
  change v ((sitePack D).symm (route h (D.index x))) = _
  rw [route_index]
  change v ((sitePack D).symm (sitePack D x)) = v ((siteIndex D).symm (siteIndex D x))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
