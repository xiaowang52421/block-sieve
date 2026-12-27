import BSV2.AppendixScaleFactorySliceWork

/-! Arbitrary polynomial base, fixed gaps, shared bank and no supplied
frame. Only the generated tick fields and the site-major input are read. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b G F N U n k X a R L p r m S d t c l j D B : ℕ}
variable {u v s : Mem} {f : Provider b} {P : Bank.Plan b}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
namespace Slice.Mode
variable (op : Mode)

theorem placed [Fact (1<b)] [NeZero L] (neg adj rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (hp : c+6≤p) (ht : t≤(m+2)^c) (hk : k≤(m+2)^c)
    (hL : L≤Boundary.lanes b (H m)) (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hD : 0<D) (hj : j<G/D)
    (hx : BareSeed W C T A (board (boardAt m c t) G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) u (dataAt m c t) Y) :
    let q : Call := ⟨m,S,t,L,G,F,total I,U,n,k,D,j,neg,adj,rev⟩
    op.Performs f l c p q u (op.budget f m S U d r k (weights T neg) D j)
      (fun v => Keeps t ((m+2)^(c+5)) u v ∧
        (∀ i, (f.plan m S t).stop ≤ i → i < (q.layout c).ports.input → v i=u i) ∧
        Resident (f.plan m S t) W C T A (q.layout c) F n v ∧
        Groups (Radix.code C) v (dataAt m c t)
          (op.apply W M (weights T neg) (chunk G D j) (ell m) adj rev Y)) := by
  intro q
  have hpos := place h hp ht hk
  intro s
  obtain ⟨v,hv,hk',hs,hready,hout⟩ := op.cold s neg adj rev h.reserve ht hpos.board
    hpos.count hL hl hunit hpos.cache hD hj hx hm Y hy hpos.gap hpos.hi
  refine ⟨v,?_,hpos.retain hk',hs,hready,hout⟩
  rw [q.args_eq f c s]
  exact hv

end Slice.Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

