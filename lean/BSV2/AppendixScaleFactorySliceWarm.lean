import BSV2.AppendixScaleFactorySliceBridge

/-! Exact charge decomposition and a reusable scan with a warm bank.
The caller gets the same bank and an intact raw directory on return. -/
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
variable (op : Mode) {p₀ : ℕ}

noncomputable def budget (f : Provider b) (m S U d r k : ℕ)
    (w : ∀ i, I i → ℤ) (D j : ℕ) :=
  S/H m^r+k*op.transform U (ell m) (d+98) (f.alpha m) w D j

noncomputable def details (f : Provider b) (m U n k d : ℕ)
    (w : ∀ i, I i → ℤ) (D j : ℕ) :=
  siteOverhead k (total I) U+tagTime n+op.table b U n k (ell m) (d+97) (f.alpha m) w D j

omit [∀ i, DecidableEq (I i)] in
theorem combined (h : f.Calibrated m S c p r d G F (total I) U n)
    (w : ∀ i, I i → ℤ) (k D j : ℕ) :
    6+f.time m S+op.details f m U n k d w D j ≤ op.budget f m S U d r k w D j := by
  have env := h.small.envelope
  have he := (max_le_iff.mp h.cost).1
  have hv := op.invoice (b:=b) (n:=n) (D:=D) (j:=j) (k:=k)
    w env.order env.size (f.nonneg m) he (high_ell h.bank.large)
  unfold details budget
  rw [show d+98=d+97+1 by omega]
  exact (Nat.add_le_add_left hv (6+f.time m S)).trans
    ((Nat.add_assoc ..).ge.trans (Nat.add_le_add_right h.startup _))

theorem warm [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : f.Calibrated m S c p r d G F (total I) U n)
    (ha : a≤(m+2)^p) (hk : k≤(m+2)^p) (hL : L≤Boundary.lanes b (H m))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hbase : (f.plan m S t).stop≤a) (hD : 0<D) (hj : j<G/D)
    (hr : (f.plan m S t).ready u)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) u p₀ Y)
    (hgap : buf a G F (total I) U n k (f.scratch m S)+k*(U*total I)≤p₀)
    (hroom : p₀+k*(U*total I)≤2^RAM.wordBits m (p+2)-1) :
    let w := board a G F (total I) U (2*n) k
    let P := f.plan m S t
    let frame₀ := siteRegs s P a L G F (total I) U n k (f.scratch m S) D j (ell m) p₀ neg adj rev
    ∃ v, Cmd.Runs u frame₀ (2^RAM.wordBits m (p+2)-1)
        (op.details f m U n k d (weights T neg) D j) v (op.site b l f.driver) ∧
      Untouched w.ports.input (p₀+k*(U*total I)) u v ∧
      Resident P W C T A w F n v ∧
      Groups (Radix.code C) v p₀ (op.apply W M (weights T neg) (chunk G D j) (ell m) adj rev Y) := by
  have hb := h.bounds ha hk hL hl hunit hbase hD hj hr
  obtain ⟨v,hv,hout⟩ := op.site_ok s neg adj rev hb hr hx hm Y hy hgap hroom
  rw [f.code] at hv
  have he := op.table_bound (weights T neg) hb (h.bank.paid t u hr) (f.nonneg m)
    (max_le_iff.mp h.cost).2 A
  exact ⟨v,hv.mono (Nat.add_le_add_left he _),hout⟩

end Slice.Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

