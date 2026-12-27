import BSV2.AppendixScaleTransitBatch

/-! Boundary adapter for the mainline's site-major packing. One
disjoint dense buffer suffices for either direction. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}
variable {d : ℕ} {Y : Fin k → Address I × Fin U → V b L}

def siteRows (C : Radix.Letters I) (Y : Fin k → Address I × Fin U → V b L) :=
  fun (i : Fin k) (x : Fin (total I)) (j : Fin U) => Y i ((Radix.code C).symm x,j)

theorem siteRows_iff :
    Groups (Radix.code C) m a Y ↔ Slabs m a (siteRows C Y) := by
  constructor
  · intro h i x j
    have hz := h i ((Radix.code C).symm x) j
    simpa only [siteRows,row,Equiv.apply_symm_apply,Grid.total] using hz
  · intro h i x j
    have hz := h i (Radix.code C x) j
    simpa only [siteRows,row,Equiv.symm_apply_apply,Grid.total] using hz

theorem coordRows_iff :
    WholeData C m a Y ↔ Slabs m a (fun i j x => siteRows C Y i x j) := by
  constructor
  · intro h i j x
    have hz := h i j ((Radix.code C).symm x)
    simpa only [siteRows,Equiv.apply_symm_apply] using hz
  · intro h i j x
    have hz := h i j (Radix.code C x)
    simpa only [siteRows,Equiv.symm_apply_apply] using hz

theorem from_site_ok (s : Mem) (hs : Planes.Space b L B) (hn : total I≤B) (hu : U≤B)
    (hc : k≤B) (ha : a+k*(total I*U)≤B) (hd : d+k*(total I*U)≤B)
    (hp : Apart a (k*(total I*U)) d (k*(total I*U))) (hy : Groups (Radix.code C) m a Y) :
    ∃ v, Cmd.Runs m (batchRegs s (total I) U a d k) B (exchangeTime k (total I) U) v exchange ∧
      Keeps d (k*(total I*U)) m v ∧ WholeData C v d Y := by
  obtain ⟨v,hv,hk,hout⟩ := exchange_ok s hs hn hu hc ha hd hp (siteRows_iff.mp hy)
  exact ⟨v,hv,hk,coordRows_iff.mpr hout⟩

theorem to_site_ok (s : Mem) (hs : Planes.Space b L B) (hn : total I≤B) (hu : U≤B)
    (hc : k≤B) (ha : a+k*(U*total I)≤B) (hd : d+k*(U*total I)≤B)
    (hp : Apart a (k*(U*total I)) d (k*(U*total I))) (hy : WholeData C m a Y) :
    ∃ v, Cmd.Runs m (batchRegs s U (total I) a d k) B (exchangeTime k U (total I)) v exchange ∧
      Keeps d (k*(U*total I)) m v ∧ Groups (Radix.code C) v d Y := by
  obtain ⟨v,hv,hk,hout⟩ := exchange_ok s hs hu hn hc ha hd hp (coordRows_iff.mp hy)
  exact ⟨v,hv,hk,siteRows_iff.mpr hout⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
