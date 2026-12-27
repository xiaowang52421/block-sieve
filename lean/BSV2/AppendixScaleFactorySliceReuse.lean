import BSV2.AppendixScaleFactorySlicePlaced

/-! The warm Work interface retains the entire low prefix, including
all cache pages. It accepts the same caller and the same cost ceiling. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {X : Type} {Γ : Gen.Emit.Frame X} {b c p d r l : ℕ} {f : Provider b}

namespace Mode
variable (op : Mode)
def Replays (f : Provider b) (l c p : ℕ) (q : Call) (u : Mem) (time : ℕ)
    (post : Mem → Prop) :=
  ∀ s, ∃ v, Cmd.Runs u (frame s (q.args c)) (2^RAM.wordBits q.m (p+2)-1)
    time v (op.site b l f.driver) ∧ post v

theorem reuse {q : X → Call} {time : X → ℕ} {post : X → Mem → Prop}
    (ha : Available Γ q)
    (hr : ∀ x, op.Replays f l c p (q x) (Γ.mem x) (time x) (post x)) :
    Work Γ time post :=
  Work.call (op.site b l f.driver) (ha.args c) (wordWide ha.input (p+2))
    (fun x => hr x (Γ.regs x))

variable {q : Call} {u : Mem} {z t : ℕ} {P Q : Mem → Prop}

theorem Replays.post (h : op.Replays f l c p q u t P)
    (hp : ∀ v, P v → Q v) : op.Replays f l c p q u t Q := by
  intro s
  obtain ⟨v,hv,hs⟩ := h s
  exact ⟨v,hv,hp v hs⟩

theorem Replays.mono (h : op.Replays f l c p q u t P)
    (ht : t≤z) : op.Replays f l c p q u z P := by
  intro s
  obtain ⟨v,hv,hs⟩ := h s
  exact ⟨v,hv.mono ht,hs⟩

end Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice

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

theorem resident [Fact (1<b)] [NeZero L] (neg adj rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (hp : c+6≤p) (ht : t≤(m+2)^c) (hk : k≤(m+2)^c)
    (hL : L≤Boundary.lanes b (H m)) (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hD : 0<D) (hj : j<G/D)
    (hr : (f.plan m S t).ready u)
    (hx : BareSeed W C T A (board (boardAt m c t) G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) u (dataAt m c t) Y) :
    let q : Call := ⟨m,S,t,L,G,F,total I,U,n,k,D,j,neg,adj,rev⟩
    op.Replays f l c p q u (op.budget f m S U d r k (weights T neg) D j)
      (fun v => Keeps t ((m+2)^(c+5)) u v ∧
        (∀ i < (q.layout c).ports.input, v i=u i) ∧
        Resident (f.plan m S t) W C T A (q.layout c) F n v ∧
        Groups (Radix.code C) v (dataAt m c t)
          (op.apply W M (weights T neg) (chunk G D j) (ell m) adj rev Y)) := by
  intro q
  have hpos := place h hp ht hk
  intro s
  obtain ⟨v,hv,hk',hready,hout⟩ := op.warm (push s S) neg adj rev h.reserve hpos.board
    hpos.count hL hl hunit hpos.cache hD hj hr hx hm Y hy hpos.gap hpos.hi
  have hlow : t≤(q.layout c).ports.input :=
    (Nat.le_add_right _ _).trans (board_memory (boardAt m c t) G F (total I) U (2*n) k S).1
  have hsub : Untouched t (dataAt m c t+k*(U*total I)) u v :=
    fun i hi => hk' i (hi.imp_left (fun hj => hj.trans_le hlow))
  refine ⟨v,?_,hpos.retain hsub,fun i hi => hk' i (Or.inl hi),hready,hout⟩
  rw [q.args_eq f c s]
  exact hv.mono ((Nat.le_add_left _ _).trans (op.combined h (weights T neg) k D j))

end Slice.Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

