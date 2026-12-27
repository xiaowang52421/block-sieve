import BSV2.GeneratedArray
import BSV2.LunaReachFlatMeta
import BSV2.LunaScaleFlatLocalBridge

/-! Ordinary header and layer arrays suffice for the dense and sparse
tensor interfaces. In particular none of the abstract access operations
or the ability to run under an arbitrary stack extension is assumed. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Polynomial AdjoinRoot Tensor
variable {A : Type} {Γ : Scope A} {g u f : A → ℕ} {b : ℕ}
  {I : ∀ x, Fin (g x) → Type} [∀ x j, Fintype (I x j)]
  {Q : A → (ZMod b)[X]} {U : ∀ x, Radix.Letters (I x)}
  {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))} {v a : A → ℕ → ℕ}

theorem generated_local_tables
    (cu : Calc Γ u) (cf : Calc Γ f) (sf : Short Γ.toFrame f)
    (hm : ∀ x, (Q x).Monic) (hp : ∀ x, 0 < (Q x).natDegree)
    (hc : ∀ x j, Fintype.card (I x j) = a x j.val)
    (hf : ∀ x j, Fintype.card (I x j) ≤ f x)
    (header : WritesArray Γ u f (FlatMeta.size g Q)
      (FlatMeta.words (fun x => (ps x).length) g Q a))
    (rows : WritesArray Γ u f
      (fun x => localWords (ps x).length (g x) (f x) (Q x).natDegree) v)
    (hr : ∀ E : Ext Γ Q, LocalWords E U ps f v) :
    ∃ (E : Ext Γ Q) (h : Atlas Γ U), LocalTables h E ps := by
  have ht := header.table cu cf
  have hg : Short Γ.toFrame g := header.short.mono (by intro x; unfold FlatMeta.size; omega)
  have he : Short Γ.toFrame (fun x => (Q x).natDegree) :=
    header.short.mono (by intro x; unfold FlatMeta.size; omega)
  obtain ⟨d,hd⟩ := sf
  have ha : ∃ d : ℕ, ∀ x i, i < g x → a x i ≤ Γ.control x^d := by
    refine ⟨d,fun x i hi => ?_⟩
    exact (hc x ⟨i,hi⟩).symm.le.trans ((hf x ⟨i,hi⟩).trans (hd x))
  let E := FlatMeta.extension ht hm hp he
  let h := FlatMeta.atlas (U:=U) ht hg ha hc
  exact ⟨E,h,(hr E).tables (rows.table cu cf) cf hf (FlatMeta.length_calc ht)⟩

end BSV2.RAM.Gen
