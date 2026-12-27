import BSV2.AppendixGridLayout

/-!
The selected cells are addressed by their original mixed-radix ranks.
The physical permutation sends them to consecutive cube intervals.
It need not compute the inverse of a function on mathematical addresses.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
namespace Layout
variable (D : Layout I)

theorem tag_of_site (x : Address I) (h : x ∈ D.selected) :
    (cubes D.pairs x).1 ∈ D.tags := by
  rw [keep_iff]
  apply (D.whole _ (cubes D.pairs x).2 _).mp
  simpa only [SparseCount.decode,Sigma.eta,Equiv.symm_apply_apply] using h

def node (x : D.Site) : D.Node :=
  ⟨(cubes D.pairs x.val).1,D.tag_of_site x.val x.property⟩

def site (z : D.Node) (v : Bits D.pairs z.val) : D.Site :=
  ⟨SparseCount.decode D.pairs z.val v,
    (D.whole z.val _ _).mp ((keep_iff z.val).mp z.property)⟩

theorem recovers (x : D.Site) :
    D.site (D.node x) (cubes D.pairs x.val).2 = x :=
  Subtype.ext ((cubes D.pairs).symm_apply_apply _)

def within (p : Σ z, Bits D.pairs z) := (localCode D.pairs p.1 p.2).val

def inside (x : Address I) := D.within (cubes D.pairs x)

def pack (x : D.Site) : Fin D.V :=
  ⟨D.offset (D.node x).val + D.inside x.val,
    (Nat.add_lt_add_left (show D.inside x.val < D.scale (D.node x).val from Fin.isLt _) _).trans_le
      (D.block_end _)⟩

theorem pack_site (z : D.Node) (v : Bits D.pairs z.val) :
    (D.pack (D.site z v)).val =
      D.offset z.val + (localCode D.pairs z.val v).val := by
  simp only [pack,node,inside,site,SparseCount.decode,Equiv.apply_symm_apply]
  rfl

theorem pack_eq {z z' : D.Node} {v : Bits D.pairs z.val} {w : Bits D.pairs z'.val}
    (h : D.pack (D.site z v) = D.pack (D.site z' w)) :
    D.site z v = D.site z' w := by
  have he := congrArg Fin.val h
  rw [pack_site,pack_site] at he
  by_cases hz : z=z'
  · subst z'
    have hv := (localCode D.pairs z.val).injective (Fin.ext (Nat.add_left_cancel he))
    rw [hv]
  have h₁ : (localCode D.pairs z.val v).val < D.scale z.val := Fin.isLt _
  have h₂ : (localCode D.pairs z'.val w).val < D.scale z'.val := Fin.isLt _
  have := D.separated z z' hz
  omega

theorem pack_bijective : Function.Bijective D.pack := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_,by simp [Site,V]⟩
  rw [← D.recovers x,← D.recovers y] at h ⊢
  exact D.pack_eq h

theorem position_site (z : D.Node) (v : Bits D.pairs z.val) :
    (D.pack (D.site z v)).val = D.offset z.val +
      (cubeCode _ (positions D.pairs z.val v)).val := by
  rw [position,D.pack_site]

theorem disjoint_sites (z : D.Node) :
    D.offset z.val + 2^dim D.pairs z.val ≤ D.V := D.block_end z

end Layout
end BSV2.Appendix.Gen.Emit.Grid
