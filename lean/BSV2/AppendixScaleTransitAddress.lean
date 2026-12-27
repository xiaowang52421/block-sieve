import BSV2.AppendixScaleFactoryBound

/-! A selected transfer uses [group, site, coordinate] locally and
[group, coordinate, site] externally. Each address map is one-to-one. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}

abbrev Point (D : Grid.Layout I) (k U : ℕ) := Fin k × D.Site × Fin U
noncomputable def pos (D : Grid.Layout I) (x : Point D k U) :=
  (x.1.val*D.V+(D.index x.2.1).val)*U+x.2.2.val

def dense (C : Radix.Letters I) (a : ℕ) (i : Fin k) (x : Address I) (j : Fin U) :=
  a+((i.val*U+j.val)*total I+(Radix.code C x).val)

noncomputable def addr (D : Grid.Layout I) (a u : ℕ) (side : Bool) (x : Point D k U) :=
  if side then dense D.letters a x.1 x.2.1.val x.2.2 else u+pos D x

theorem pos_lt (x : Point D k U) : pos D x<k*(D.V*U) := by
  rw [← Nat.mul_assoc]
  exact flat_lt (flat_lt x.1.isLt (D.index x.2.1).isLt) x.2.2.isLt

theorem dense_bounds (C : Radix.Letters I) (a : ℕ) (i : Fin k) (x : Address I) (j : Fin U) :
    a≤dense C a i x j ∧ dense C a i x j<a+k*(U*total I) := by
  rw [← Nat.mul_assoc]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (flat_lt (flat_lt i.isLt j.isLt)
    (show (Radix.code C x).val<total I from Fin.isLt _)) _⟩

theorem cover (D : Grid.Layout I) (hq : q<k*(D.V*U)) :
    ∃ x : Point D k U, pos D x=q := by
  rw [← Nat.mul_assoc] at hq
  obtain ⟨v,j,hv⟩ := flat_cover hq
  obtain ⟨i,y,hy⟩ := flat_cover v.isLt
  obtain ⟨x,rfl⟩ := D.index_bijective.2 y
  exact ⟨(i,x,j),by simp only [pos,hy,hv]⟩

theorem split_eq {a d : ℕ} {x y : Fin N} (h : a*N+x.val=d*N+y.val) :
    a=d ∧ x=y := by
  have hx := flat_parts a x
  have hy := flat_parts d y
  rw [h] at hx
  exact ⟨hx.1.symm.trans hy.1,Fin.ext (hx.2.symm.trans hy.2)⟩

theorem dense_eq {i i' : Fin k} {x y : Address I} {j j' : Fin U}
    (h : dense C a i x j=dense C a i' y j') : i=i' ∧ x=y ∧ j=j' := by
  have hw := split_eq (x:=Radix.code C x) (y:=Radix.code C y) (Nat.add_left_cancel h)
  have hv := split_eq (x:=j) (y:=j') hw.1
  exact ⟨Fin.ext hv.1,(Radix.code C).injective hw.2,hv.2⟩

theorem addr_inj (D : Grid.Layout I) (a u : ℕ) (side : Bool) :
    Function.Injective (addr (k:=k) (U:=U) D a u side) := by
  rintro ⟨i,x,j⟩ ⟨i',y,j'⟩ h
  cases side with
  | false =>
    change u+((i.val*D.V+(D.index x).val)*U+j.val)=u+((i'.val*D.V+(D.index y).val)*U+j'.val) at h
    have hv := split_eq (x:=j) (y:=j') (Nat.add_left_cancel h)
    have hw := split_eq (x:=D.index x) (y:=D.index y) hv.1
    exact Prod.ext (Fin.ext hw.1) (Prod.ext (D.index_bijective.1 hw.2) hv.2)
  | true =>
    change dense D.letters a i x.val j=dense D.letters a i' y.val j' at h
    obtain ⟨h₁,h₂,h₃⟩ := dense_eq h
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)

def WholeData (C : Radix.Letters I) (m : Mem) (a : ℕ)
    (Y : Fin k → Address I × Fin U → V b L) :=
  ∀ i : Fin k, Physical C m (a+i.val*(U*total I)) (Y i)

def Selected (D : Grid.Layout I) (m : Mem) (a u : ℕ) (side : Bool)
    (Y : Fin k → Address I × Fin U → V b L) :=
  ∀ x : Point D k U, Rep (Y x.1 (x.2.1.val,x.2.2)) (m (addr D a u side x))

variable {Y : Fin k → Address I × Fin U → V b L}

theorem whole_iff : WholeData C m a Y ↔
    ∀ i x j, Rep (Y i (x,j)) (m (dense C a i x j)) := by
  have he (i : Fin k) (x : Address I) (j : Fin U) :
      dense C a i x j=a+i.val*(U*total I)+j.val*total I+(Radix.code C x).val := by
    unfold dense
    ring
  exact ⟨fun h i x j => by rw [he];exact h i j x,fun h i j x => by rw [← he];exact h i x j⟩

theorem compact_iff : Selected D m a u false Y ↔
    Groups (encoding D) m u (fun i => gather D (Y i)) := by
  have he (i : Fin k) (x : D.Site) (j : Fin U) :
      addr D a u false (i,x,j)=u+i.val*(D.V*U)+(D.index x).val*U+j.val := by
    change u+((i.val*D.V+(D.index x).val)*U+j.val)=_
    ring
  constructor
  · intro h i x j
    have hv := h (i,x,j)
    rw [he] at hv
    exact hv
  · rintro h ⟨i,x,j⟩
    rw [he]
    exact h i x j

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
