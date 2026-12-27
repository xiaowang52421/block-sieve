import BSV2.ListedGridSequence
import BSV2.LunaSectionVDenseAtlas
import BSV2.LunaReachVDenseVolumeSelect
import BSV2.LunaReachGenericVisible
import BSV2.LunaScaleVDenseOrder

/-! Emit a consecutive slice on an enumerated subset of the original axes. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Gen.Emit.Bank Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l : ℕ} {z : ZMod b} {A : Type} {Γ : Scope A}
  {m d n k F : A → ℕ} {J : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (m x))}
  {sel : ∀ x, Fin (d x) ≃ ↥(axes x)}
  {α : ℝ}

theorem selected_writer [Fact (1<b)] (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (w : LocalTables h E ps)
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val))
    (cd : Calc Γ d) (sd : Short Γ.toFrame d)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x ≤ (ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x i, Fintype.card (J x i) ≤ F x) :
    Writer Γ (fun x => Fintype.card (Address (fun i => J x (sel x i).val)))
      (fun x => sequenceLength W (d x) (F x)
        (Fintype.card (Address (fun i => J x (sel x i).val))) (Q x).natDegree (n x))
      (fun x => Sequence W (E.basis x) (fun i => U x (sel x i).val)
        (fun i a => Sync.pieceSchedule (ps x) (sel x i).val (k x+a)) (n x) (F x)) := by
  let s := fun x i => (sel x i).val
  let emb : ∀ x, Fin (d x) ↪ Fin (m x) := fun x =>
    ⟨s x,fun i j hij => (sel x).injective (Subtype.ext hij)⟩
  have ha' : ∀ x i, 0 < Fintype.card (J x (s x i)) := fun x i => ha x (s x i)
  have hw' : Wide Γ.toFrame (fun x => Fintype.card (Address (fun i => J x (s x i)))) :=
    selectedVolume_wide ha emb hw
  have hv : ∀ x, 0 < Fintype.card (Address (fun i => J x (s x i))) := by
    intro x
    rw [← Radix.size_eq]
    exact Finset.prod_pos (fun i _ => ha' x i)
  have h' := h.selected (Link.refl Γ) cd sd s cs
  have v' := Atlas.Visible.selectedSlice h (Link.refl Γ) cd sd s cs w.visible
    (k:=k) (n':=n) ck hk
  have v'' : h'.Visible E n (fun x i a => Sync.pieceSchedule (ps x) (s x i) (k x+a)) := v'
  intro Y Δ f r a ra he
  exact (sequence_writer (Γ:=Γ) (h:=h') (E:=E) W hl hz v'' cn sn cf sf (fun x i => hf x (s x i))
    hv (h'.volumeCalc ha' hw')) r ra he

end BSV2.RAM.Gen.ListedGrid