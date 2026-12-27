import BSV2.AppendixScaleFactoryCalibration

/-! Bank installation writes below the raw input region. All subsequent
calls may reuse its pages and the tagged directory simultaneously. -/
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

omit [∀ i, DecidableEq (I i)] in
theorem BareSeed.above (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n u)
    (hk : ∀ z, a≤z → v z=u z) :
    BareSeed W C T A (board a G F (total I) U (2*n) k) F n v := by
  let w := board a G F (total I) U (2*n) k
  have h₁ : a≤w.ports.radix := Nat.le_add_right ..
  have h₂ : a≤w.reference := h₁.trans (Nat.le_add_right ..)
  have h₃ : a≤w.ports.input := h₂.trans (Nat.le_add_right ..)
  have hr := hx.reference.arities
  refine ⟨⟨⟨hr.room,hr.bound,fun i => (hk _ (h₁.trans (Nat.le_add_right ..))).trans
    (hr.reads i)⟩,hx.reference.room,fun i x => ?_⟩,
    fun i => (hk _ (Nat.le_add_right a _)).trans (hx.polynomial i),fun t ht i x => ?_⟩
  · exact (hk _ (h₂.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans
      (hx.reference.entries i x)
  · have hq := hx.query t ht i x
    have lower (z : ℕ) : a≤w.ports.record G F U z := h₃.trans (Nat.le_add_right ..)
    have hsrc : a≤w.ports.srcAt G F U t i.val (C i x).val := by
      unfold Ports.srcAt Ports.monoBase
      have := lower (2*t)
      omega
    have hval : a≤w.ports.scaleAt G F U t i.val (C i x).val := by
      unfold Ports.scaleAt Ports.monoBase
      have := lower (2*t)
      omega
    have hlink : a≤w.ports.linkAt G F U t i.val (C i x).val := by
      unfold Ports.linkAt Ports.shearBase
      have := lower (2*t+1)
      omega
    exact ⟨(hk _ hsrc).trans hq.source,fun z =>
      (hk _ (hval.trans (Nat.le_add_right ..))).trans (hq.scale z),(hk _ hlink).trans hq.link⟩

omit [∀ i, DecidableEq (I i)] in
theorem Preserves.outside {D : Grid.Layout I} {lo : ℕ} (h : Preserves D lo a k U u v)
    (hl : lo≤a) : Keeps lo (a+k*(U*total I)-lo) u v := by
  intro i hi
  apply h i (by omega)
  intro x he
  have hb := Transit.dense_bounds D.letters a x.1 x.2.1.val x.2.2
  change i=Transit.dense D.letters a x.1 x.2.1.val x.2.2 at he
  omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

