import BSV2.AppendixGridBundle

/-!
The persistent data are [N,V,M], then three columns with capacity N.
At most the first V, M and M words, respectively, are inspected.
The lookup specification refers directly to physical word addresses.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

def storage (N : ℕ) := 3+3*N

def routeAt (o : ℕ) := o+3
def widthAt (o N : ℕ) := o+3+N
def offsetAt (o N : ℕ) := o+3+2*N

structure Ledger (D : Layout I) (m : Mem) (o : ℕ) : Prop where
  full : m o = total I
  volume : m (o+1) = D.V
  blocks : m (o+2) = D.M
  route : ∀ x : D.Site, m (routeAt o+(D.index x).val) = (D.pack x).val
  width : ∀ z : D.Node, m (widthAt o (total I)+(D.serial z).val) = dim D.pairs z.val
  offset : ∀ z : D.Node, m (offsetAt o (total I)+(D.serial z).val) = D.offset z.val

theorem Present.ledger (h : Present D m (o+3))
    (h₀ : m o = total I) (h₁ : m (o+1) = D.V) (h₂ : m (o+2) = D.M) : Ledger D m o := by
  have hs (z : D.Node) : D.originAt z.val ∈ D.selected ∧
      D.siteKey (D.originAt z.val) = Query.root.value D (D.originAt z.val) :=
    ⟨(keep_iff _).mp z.property,by rw [Query.root_key,D.origin_tag];rfl⟩
  refine ⟨h₀,h₁,h₂,fun x => h.route x.val (Fin.isLt _) ⟨x.property,trivial⟩,?_,?_⟩
  · intro z
    have he := h.width (D.originAt z.val) (Fin.isLt _) (hs z)
    change _ = Query.width.value D (D.originAt z.val) at he
    rw [Query.width_eq,D.origin_tag] at he
    exact he
  · intro z
    exact h.offset (D.originAt z.val) (Fin.isLt _) (hs z)

theorem Ledger.transfer (h : Ledger D m o)
    (hc : ∀ i, o ≤ i → i < o+storage (total I) → w i=m i) : Ledger D w o := by
  unfold storage at hc
  refine ⟨(hc o le_rfl (by omega)).trans h.full,
    (hc (o+1) (by omega) (by omega)).trans h.volume,
    (hc (o+2) (by omega) (by omega)).trans h.blocks,?_,?_,?_⟩
  · intro x
    have hi := (D.index x).isLt.trans_le D.size_le
    unfold routeAt
    rw [hc _ (by omega) (by omega)]
    exact h.route x
  · intro z
    have hi := (D.serial z).isLt.trans_le (D.blocks_le.trans D.size_le)
    unfold widthAt
    rw [hc _ (by omega) (by omega)]
    exact h.width z
  · intro z
    have hi := (D.serial z).isLt.trans_le (D.blocks_le.trans D.size_le)
    unfold offsetAt
    rw [hc _ (by omega) (by omega)]
    exact h.offset z

theorem Ledger.left (h : Ledger D m o) (hk : Keeps a N m w) (he : o+storage (total I) ≤ a) :
    Ledger D w o := h.transfer (fun i _ hi => hk i (Or.inl (hi.trans_le he)))

theorem Ledger.right (h : Ledger D m o) (hk : Keeps a N m w) (he : a+N ≤ o) :
    Ledger D w o := h.transfer (fun i hi _ => hk i (Or.inr (he.trans hi)))

end BSV2.Appendix.Gen.Emit.Grid
