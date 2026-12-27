import BSV2.AppendixScaleFactoryBankCall

/-! Cold start through the actual bank installer and through the tag,
selection, installation, vector and scatter commands in a single run. -/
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

namespace Provider

def launch (f : Provider b) (l : ℕ) := Cmd.seq (f.init 33) (generated b l f.driver)

noncomputable def fee (f : Provider b) (m S U d r k : ℕ)
    (w : ∀ i, I i → ℤ) (D j : ℕ) :=
  S/H m^r+k*SparseCount.scan (denseCap U (ell m) (d+97) (f.alpha m)) w (ell m) D j

theorem Calibrated.launch_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (ht : t≤(m+2)^c) (ha : a≤(m+2)^p) (hk : k≤(m+2)^p)
    (hL : L≤Boundary.lanes b (H m)) (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hbase : (f.plan m S t).stop≤a) (hD : 0<D) (hj : j<G/D)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let w := board a G F (total I) U (2*n) k
          Transit.WholeData C u (w.stop (total I) U (f.scratch m S)) Y) :
    let w := board a G F (total I) U (2*n) k
    let J := chunk G D j
    let hit := whole_hits (weights T neg) J (ell m)
    let p' := w.stop (total I) U (f.scratch m S)
    let P := f.plan m S t
    let code := w.startRegs (push (push s S) p') P L G F (total I) U (2*n) k D j (ell m) neg rev
    ∃ v, Cmd.Runs u code (2^RAM.wordBits m (p+2)-1)
        (f.fee m S U d r k (weights T neg) D j) v (f.launch l) ∧
      P.ready v ∧ Preserves (home C hit) t p' k U u v ∧
      (∀ i, P.stop ≤ i → i < w.ports.input → v i=u i) ∧
      Transit.WholeData C v p' (Transit.replace (home C hit) Y
        (fun i => evaluate (oriented rev (W.expandMatrix (partialOp M Jᶜ))) (Y i))) := by
  let w := board a G F (total I) U (2*n) k
  let p' := w.stop (total I) U (f.scratch m S)
  let P := f.plan m S t
  let code := w.startRegs (push (push s S) p') P L G F (total I) U (2*n) k D j (ell m) neg rev
  obtain ⟨z,hz,hkeep,hready⟩ := h.bank.init_ok ht u code (slot:=33) rfl rfl rfl
  have hm₀ := board_memory a G F (total I) U (2*n) k (f.scratch m S)
  have hlow : P.stop≤w.ports.input := hbase.trans hm₀.1
  have hhigh : w.ports.input≤p' := (Nat.le_add_right _ _).trans hm₀.2.2
  have hsafe (i : ℕ) (hi : P.stop ≤ i) : z i=u i :=
    hkeep i (Or.inr ((f.stop m S t).ge.trans hi))
  have hy' := Transit.WholeData.retain (v:=z) hy (fun i hi _ =>
    hsafe i (hlow.trans (hhigh.trans hi)))
  have hx' := hx.above (v:=z) (fun i hi => hsafe i (hbase.trans hi))
  obtain ⟨v,hv,hk',hout⟩ := run_generated (push s S) neg rev h.small h.bank.large ha hk
    h.bank.scratch h.bank.modulus hL hl hunit hbase (h.bank.covers hready h.grid)
    hD hj (h.bank.sound t) hready (h.bank.paid t z hready) (f.nonneg m) h.cost hx' hm Y hy'
  rw [f.code] at hv
  have htv : t≤P.stop := (f.base m S t).ge.trans (h.bank.sound t).header
  have keep := hk'.outside hhigh
  refine ⟨v,(Cmd.seq_ok hz hv).mono ?_,(h.bank.sound t).stable hready keep hlow,?_,?_,hout⟩
  · have hh := h.overhead
    unfold fee
    omega
  · intro i hi hne
    exact (hk' i (hi.imp_left (fun hu => hu.trans_le (htv.trans hlow))) hne).trans
      (hkeep i (hi.imp_right (fun hu => (f.stop m S t).ge.trans
        (hlow.trans (hhigh.trans hu)))))
  · intro i hi hu
    exact (keep i (Or.inl hu)).trans (hsafe i hi)

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

