import BSV2.AppendixScaleFactorySliceWarm

/-! A single cold command from the raw input. A later call can use
the returned resident plan and pay only the warm charge. -/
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

variable {p₀ : ℕ}
def coldCode (f : Provider b) (l : ℕ) :=
  Cmd.seq (f.init 35) (op.site b l f.driver)

theorem cold [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (ht : t≤(m+2)^c) (ha : a≤(m+2)^p) (hk : k≤(m+2)^p) (hL : L≤Boundary.lanes b (H m))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hbase : (f.plan m S t).stop≤a) (hD : 0<D) (hj : j<G/D)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) u p₀ Y)
    (hgap : buf a G F (total I) U n k (f.scratch m S)+k*(U*total I)≤p₀)
    (hroom : p₀+k*(U*total I)≤2^RAM.wordBits m (p+2)-1) :
    let w := board a G F (total I) U (2*n) k
    let P := f.plan m S t
    let frame₀ := siteRegs (push s S) P a L G F (total I) U n k (f.scratch m S) D j (ell m) p₀ neg adj rev
    ∃ v, Cmd.Runs u frame₀ (2^RAM.wordBits m (p+2)-1)
        (op.budget f m S U d r k (weights T neg) D j) v (op.coldCode f l) ∧
      Untouched t (p₀+k*(U*total I)) u v ∧
      (∀ i, P.stop ≤ i → i < w.ports.input → v i=u i) ∧
      Resident P W C T A w F n v ∧
      Groups (Radix.code C) v p₀ (op.apply W M (weights T neg) (chunk G D j) (ell m) adj rev Y) := by
  let w := board a G F (total I) U (2*n) k
  let P := f.plan m S t
  let frame₀ := siteRegs (push s S) P a L G F (total I) U n k (f.scratch m S) D j (ell m)
    p₀ neg adj rev
  obtain ⟨z,hz,hkeep,hready⟩ := h.bank.init_ok ht u frame₀ (slot:=35) rfl rfl rfl
  have hlow : a≤w.ports.input := (board_memory a G F (total I) U (2*n) k (f.scratch m S)).1
  have hmem : w.mirror≤buf a G F (total I) U n k (f.scratch m S) :=
    (board_memory a G F (total I) U (2*n) k (f.scratch m S)).2.2
  have ha' : a≤p₀ := hlow.trans ((show w.ports.input≤w.mirror from Nat.le_add_right ..).trans
    (hmem.trans ((Nat.le_add_right ..).trans hgap)))
  have hsafe (i : ℕ) (hi : P.stop ≤ i) : z i=u i := hkeep i (Or.inr ((f.stop m S t).ge.trans hi))
  have hy' := hy.retain (v:=z) (fun i hi _ => hsafe i (hbase.trans (ha'.trans hi)))
  have hx' := hx.above (v:=z) (fun i hi => hsafe i (hbase.trans hi))
  obtain ⟨v,hv,hk',hr,hout⟩ := op.warm (push s S) neg adj rev h ha hk hL hl hunit
    hbase hD hj hready hx' hm Y hy' hgap hroom
  have ht' := (f.base m S t).ge.trans ((h.bank.sound t).header.trans (hbase.trans hlow))
  refine ⟨v,(Cmd.seq_ok hz hv).mono (op.combined h _ _ _ _),?_,?_,hr,hout⟩
  · intro i hi
    exact (hk' i (hi.imp_left (fun hj => hj.trans_le ht'))).trans
      (hkeep i (hi.imp_right (fun hj => (f.stop m S t).ge.trans
        (hbase.trans (ha'.trans ((Nat.le_add_right ..).trans hj))))))
  · intro i hi hu
    exact (hk' i (Or.inl hu)).trans (hsafe i hi)

end Slice.Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

