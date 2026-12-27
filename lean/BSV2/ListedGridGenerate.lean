import BSV2.ListedGridExtract
import BSV2.ListedGridLimits
import BSV2.LunaReachNetArity
import BSV2.LunaSectionNetSelected
import BSV2.LunaSectionNetSelectedCalc
import BSV2.LunaSelectNetSize

/-! Generate a standalone circuit image for any effective consecutive slice on any enumerated subset of axes. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ x i, DecidableEq (J x i)]
  {d L : A → ℕ} {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (g x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)}
  {W : UniformShear b α} {u : ℕ}

theorem builds (W : UniformShear b α) (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : LocalTables h E ps)
    (cs : SelectsAxes Γ d g (fun x i => (sel x i).val))
    (cd : Calc Γ d) (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x ≤ (ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x)
    (hα : 0≤α) (hq : ∀ x, 2≤L x) (hr : ∀ x, (Q x).natDegree≤2^(7*(L x)^3))
    (hn : ∀ x, n x≤L x^u) :
    Builds W E U ps sel k n L t u := by
  obtain ⟨F,cf,sf,hf⟩ := h.maxArity
  have hv := selected_volume_pos (d:=d) ha (fun x i => (sel x i).val)
  have cv := selected_calc h sel cs cd ha hw
  have sd := selected_count h sel
  have go := Writer.start (Writer.append (header_writer hv cd cf cv E.degree cn)
    (selected_writer (sel:=sel) W hl hz v cs cd sd cn sn ck hk ha hw cf sf hf) hv (.const 5)) ht he
  apply of_run (len:=fun x =>
    5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x))
  · apply Task.weaken go
    intro x w h
    exact ⟨h.1,saved_output (hk x) hα u (L x) (hq x) (hr x) (hn x) h.2⟩
  · exact (Budget.short (.const 5) hv).add (sequenceLength_budget W sd sf E.small sn hv)

end

end BSV2.RAM.Gen.ListedGrid
