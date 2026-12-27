import BSV2.AppendixGridScans

/-! Contents of the three compact output arrays. Widths and starting
offsets are indexed by retained roots. The permutation is indexed by
a compressed rank in the original address order. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

inductive Field where
  | route | width | offset

namespace Field

def live (f : Field) (D : Layout I) (x : Address I) : Prop :=
  x ∈ D.selected ∧ match f with
  | route => True
  | width | offset => D.siteKey x = Query.root.value D x

def row (f : Field) (D : Layout I) (x : Address I) :=
  match f with
  | route => D.siteCount (D.siteKey x)
  | width | offset => D.tagCount (D.siteKey x)

def data (f : Field) (D : Layout I) (x : Address I) :=
  match f with
  | route => D.volume (Query.root.value D x) + Query.rank.value D x
  | width => Query.width.value D x
  | offset => D.volume (D.siteKey x)

def Ready (f : Field) (D : Layout I) (m : Mem) (o r : ℕ) :=
  ∀ x, D.siteKey x < r → f.live D x → m (o+f.row D x) = f.data D x

variable {f : Field}

theorem route_site (x : D.Site) :
    route.row D x.val = (D.index x).val ∧ route.data D x.val = (D.pack x).val :=
  ⟨rfl,rfl⟩

theorem root_row (hx : x ∈ D.selected) (he : D.siteKey x = Query.root.value D x) :
    D.tagCount (D.siteKey x) = (D.serial (D.node ⟨x,hx⟩)).val := by
  rw [he]
  rfl

theorem row_lt (h : f.live D x) : f.row D x < total I := by
  cases f with
  | route => exact (D.index ⟨x,h.1⟩).isLt.trans_le D.size_le
  | width | offset =>
    have hh := root_row h.1 h.2
    exact hh.trans_lt ((D.serial (D.node ⟨x,h.1⟩)).isLt.trans_le (D.blocks_le.trans D.size_le))

theorem data_le (h : f.live D x) : f.data D x ≤ total I := by
  cases f with
  | route => exact (D.pack ⟨x,h.1⟩).isLt.le.trans D.size_le
  | width => exact (Query.width.value_lt D x).le
  | offset => exact (D.count_bounds (D.siteKey x)).2.2.trans D.size_le

theorem row_inj (hx : f.live D x) (hy : f.live D y)
    (he : f.row D x = f.row D y) : x = y := by
  cases f with
  | route => exact Prefix.inject D.siteInj hx.1 hy.1 he
  | width | offset =>
    have hx' := root_row hx.1 hx.2
    have hy' := root_row hy.1 hy.2
    have hg := D.serial_bijective.1 (Fin.ext (hx'.symm.trans (he.trans hy')))
    apply D.siteInj
    exact hx.2.trans ((congrArg (fun z : D.Node => D.tagKey z.val) hg).trans hy.2.symm)

theorem Ready.transfer (h : f.Ready D m o r) (he : ∀ i < o+total I, w i=m i) :
    f.Ready D w o r := by
  intro x hx hp
  rw [he _ (Nat.add_lt_add_left (row_lt hp) o),h x hx hp]

theorem Ready.skip (h : f.Ready D m o (D.siteKey x)) (hx : ¬f.live D x) :
    f.Ready D m o (D.siteKey x+1) := by
  intro y hy hp
  rcases (Nat.lt_succ_iff.mp hy).eq_or_lt with he|he
  · exact False.elim (hx ((D.siteInj he) ▸ hp))
  exact h y he hp

theorem Ready.write (h : f.Ready D m o (D.siteKey x)) (hx : f.live D x) :
    f.Ready D (RAM.write m (o+f.row D x) (f.data D x)) o (D.siteKey x+1) := by
  intro y hy hp
  rcases eq_or_ne y x with he|he
  · subst y
    rw [RAM.write,ite_eq_left rfl]
  have hj := mt (row_inj hp hx) he
  have hi : D.siteKey y ≠ D.siteKey x := fun eq => he (D.siteInj eq)
  rw [RAM.write,ite_eq_right (by omega),h y (by omega) hp]

end Field
end BSV2.Appendix.Gen.Emit.Grid
