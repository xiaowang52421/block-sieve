import BSV2.AppendixScaleFactorySliceReuse

/-! A complete tensor transform is one full-grid pass. A grid with
no axes is handled by a charged branch and leaves all data unchanged. -/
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

namespace Slice

def wholeCode (f : Provider b) (l : ℕ) := Cmd.branch (reg 12)
  ((Mode.dense false).coldCode f l) .skip

def WholeRun (f : Provider b) (l c p : ℕ) (q : Call) (u : Mem) (time : ℕ)
    (post : Mem → Prop) :=
  ∀ s, ∃ v, Cmd.Runs u (frame s (q.args c)) (2^RAM.wordBits q.m (p+2)-1)
    time v (wholeCode f l) ∧ post v

noncomputable def wholeBudget (f : Provider b) (m S U N d r k G : ℕ) :=
  2+(S/H m^r+k*denseCap U (ell m) (d+98) (f.alpha m) N G)

theorem run_whole [Fact (1<b)] [NeZero L] (rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (hp : c+6≤p) (ht : t≤(m+2)^c) (hk : k≤(m+2)^c)
    (hL : L≤Boundary.lanes b (H m)) (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hx : BareSeed W C T A (board (boardAt m c t) G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) u (dataAt m c t) Y) :
    let q : Call := ⟨m,S,t,L,G,F,total I,U,n,k,G,0,false,false,rev⟩
    WholeRun f l c p q u (wholeBudget f m S U (total I) d r k G)
      (fun v => Keeps t ((m+2)^(c+5)) u v ∧
        Groups (Radix.code C) v (dataAt m c t) (global W M rev Y)) := by
  intro q s
  let B := 2^RAM.wordBits m (p+2)-1
  have hn := h.bank.large.H_le
  have hg := h.small.envelope.axes
  have hz := h.small.memory.trans h.bank.large.S_le
  have h₁ := Nat.le_mul_of_pos_left (spanAt m^4) h.small.envelope.size
  have h₂ := Nat.le_self_pow (by decide : 4≠0) (spanAt m)
  have h₃ : m≤B := (Nat.le_add_right _ 2).trans ((Nat.le_self_pow (by omega : p+2≠0) _).trans
    (Nat.le_sub_one_of_lt (word_fits m (by omega : 0<p+2))))
  have hslot := slot_ok u 12 (s:=frame s (q.args c)) (x:=G) rfl (show G≤B by omega)
  by_cases hG : 0<G
  · have hj : 0<G/G := by simp [Nat.div_self hG]
    obtain ⟨v,hv,hk',_,_,hout⟩ := (Mode.dense false).placed false false rev h hp ht hk
      hL hl hunit hG hj hx hm Y hy s
    rw [Mode.all_result] at hout
    refine ⟨v,(Cmd.yes_ok hslot hG.ne' hv _).mono ?_,hk',hout⟩
    simp only [Mode.budget,Mode.transform,axes_all,Finset.card_univ,Fintype.card_fin,wholeBudget]
    omega
  · have hzero : G=0 := by omega
    have hempty : (univ : Finset (Fin G))=∅ := Finset.card_eq_zero.mp (by simp [hzero])
    have hid : global W M rev Y=Y := by
      unfold global
      rw [← Tensor.all M,hempty]
      have he : partialOp M ∅=1 := by
        unfold partialOp
        rw [← product_one]
        congr 1
      funext i x j
      simp only [evaluate,he,W.expand_one,oriented,Matrix.transpose_one,ite_self,Matrix.one_mulVec]
    rw [hzero] at hslot
    have hskip : Cmd.Runs u (frame s (q.args c)) B 1 u .skip := Trace.good_pay u (Nat.zero_le _) _
    have hpay := h.startup
    refine ⟨u,(Cmd.no_ok hslot _ hskip).mono ?_,fun _ _ => rfl,?_⟩
    · unfold wholeBudget
      omega
    · rwa [hid]

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

