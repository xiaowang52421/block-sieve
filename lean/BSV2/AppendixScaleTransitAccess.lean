import BSV2.AppendixScaleTransitMove

/-! Restriction, its sparse writeback and reusable zero padding.
Unselected words are unchanged, so a zero complement remains zero. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}
variable {Y Z : Fin k → Address I × Fin U → V b L}

theorem WholeData.retain (hy : WholeData C m a Y)
    (hk : ∀ i, a ≤ i → i < a+k*(U*total I) → v i=m i) : WholeData C v a Y := by
  rw [whole_iff] at hy ⊢
  intro i x j
  obtain ⟨hl,hh⟩ := dense_bounds C a i x j
  rw [hk _ hl hh]
  exact hy i x j

theorem WholeData.restrict (hy : WholeData D.letters m a Y) :
    Selected D m a u true Y := fun x => whole_iff.mp hy x.1 x.2.1.val x.2.2

theorem Elsewhere.local_frame (hk : Elsewhere D a u k U false m v) :
    Keeps u (k*(D.V*U)) m v := by
  intro i hi
  apply hk
  intro x
  change i ≠ u+pos D x
  have := pos_lt x
  omega

theorem Elsewhere.dense_frame (hk : Elsewhere D a u k U true m v) :
    Keeps a (k*(U*total I)) m v := by
  intro i hi
  apply hk
  intro x
  change i≠dense D.letters a x.1 x.2.1.val x.2.2
  have := dense_bounds D.letters a x.1 x.2.1.val x.2.2
  omega

variable [∀ i, DecidableEq (I i)]

def replace (D : Grid.Layout I) (Y Z : Fin k → Address I × Fin U → V b L) :=
  fun i x => if x.1∈D.selected then Z i x else Y i x

theorem Elsewhere.restore (hk : Elsewhere D a u k U true m v)
    (hy : WholeData D.letters m a Y) (hz : Selected D v a u true Z) :
    WholeData D.letters v a (replace D Y Z) := by
  rw [whole_iff] at hy ⊢
  intro i x j
  by_cases hx : x∈D.selected
  · simp only [replace,ite_eq_left hx]
    exact hz (i,⟨x,hx⟩,j)
  · simp only [replace,ite_eq_right hx]
    rw [hk]
    · exact hy i x j
    intro y he
    have e := (dense_eq (i':=y.1) (y:=y.2.1.val) (j':=y.2.2) he).2.1
    exact hx (e.symm ▸ y.2.1.property)

variable [NeZero b] (hr : Room B (total I) D.V U k r u a)
include hr

omit [∀ i, DecidableEq (I i)] in
theorem collect_ok (s : Mem) (hs : Planes.Space b L B) (hb : Back D m r)
    (hy : WholeData D.letters m a Y) :
    ∃ v, Cmd.Runs m (regs s U D.V (total I) a u r k L) B (moveTime k D.V U) v
        (move false false) ∧
      Keeps u (k*(D.V*U)) m v ∧
      Groups (encoding D) v u (fun i => gather D (Y i)) := by
  obtain ⟨v,hv,hk,hout⟩ := move_ok hr s false false hs hb (Y:=Y) (fun _ => hy.restrict)
  exact ⟨v,hv,hk.local_frame,compact_iff.mp hout⟩

theorem restore_ok (s : Mem) (hs : Planes.Space b L B) (hb : Back D m r)
    (hy : WholeData D.letters m a Y)
    (hz : Groups (encoding D) m u (fun i => gather D (Z i))) :
    ∃ v, Cmd.Runs m (regs s U D.V (total I) a u r k L) B (moveTime k D.V U) v
        (move true false) ∧
      Elsewhere D a u k U true m v ∧
      WholeData D.letters v a (replace D Y Z) := by
  obtain ⟨v,hv,hk,hout⟩ := move_ok hr s true false hs hb (Y:=Z)
    (fun _ => compact_iff.mpr hz)
  exact ⟨v,hv,hk,hk.restore hy hout⟩

theorem clear_ok (s : Mem) (hs : Planes.Space b L B) (hb : Back D m r)
    (hy : WholeData D.letters m a Y) :
    ∃ v, Cmd.Runs m (regs s U D.V (total I) a u r k L) B (moveTime k D.V U) v
        (move true true) ∧
      Elsewhere D a u k U true m v ∧
      WholeData D.letters v a (replace D Y 0) := by
  obtain ⟨v,hv,hk,hout⟩ := move_ok hr s true true hs hb (Y:=Y) (fun h => by cases h)
  exact ⟨v,hv,hk,hk.restore hy hout⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
