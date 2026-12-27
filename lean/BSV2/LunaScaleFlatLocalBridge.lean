import BSV2.LunaScaleFlatLocalRows
import BSV2.LunaScaleFlatLocalSource

/-! A single local generator for the rectangular records yields the
scope-stable local table interface. -/
namespace BSV2.RAM.Gen

open Appendix.Gen.Emit Polynomial AdjoinRoot Tensor

variable {A : Type} {Γ : Scope A} {m f nIn u d Bnd T L W : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {I : ∀ x, Fin (m x) → Type} [∀ x j, Fintype (I x j)]
  {U : ∀ x, Radix.Letters (I x)}
  {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}
  {v : A → ℕ → ℕ} {P S : A → Mem → Prop} {cmd : Cmd}

theorem LocalWords.ofSource {h : Atlas Γ U} (w : LocalWords E U ps f v)
    (src : SourceRuns P u d Bnd T cmd S) (p : InputBlock Γ nIn P)
    (cu : Calc Γ u) (cd : Calc Γ d) (hb : Wide Γ.toFrame Bnd)
    (ht : Short Γ.toFrame T) (hl : Short Γ.toFrame L) (hw : Wide Γ.toFrame W)
    (hbound : ∀ x i, i < localWords (ps x).length (m x) (f x) (Q x).natDegree → v x i ≤ W x)
    (read : ∀ x z, S x z → ∀ i, i < localWords (ps x).length (m x) (f x) (Q x).natDegree →
      z i = v x i)
    (keep : ∀ x z z', P x z → Cmd.Runs z (frame 0 [u x,d x]) (Bnd x) (T x) z' cmd →
      S x z' → Keeps 0 (L x) z z')
    (cf : Calc Γ f) (hf : ∀ x j, Fintype.card (I x j) ≤ f x)
    (cn : Calc Γ (fun x => (ps x).length)) : LocalTables h E ps :=
  w.tables (src.table p cu cd hb ht hl hw hbound read keep) cf hf cn

end BSV2.RAM.Gen
