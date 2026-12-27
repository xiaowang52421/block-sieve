import BSV2.LunaMovesShearChoices
import BSV2.LunaReachDecode

/-! A single forward shear at a numeric grid address. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U}
  {a : ∀ x, Fin (Fintype.card (Address (I x)))}
  {k : ∀ x, Fin ((m x + 1)^(β x))}

theorem Visible.shearCandidateAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cβ : Calc Γ β) (sβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (m x+1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val))
    (S : ∀ x, Layer (I x))
    (hs : ∀ x, S x = pairPlan (Grid.Clock.pairs (fun i => (P x i (r x)).combine))) :
    Detect Γ (fun x => codeDecode (k x) ∈ choices (S x) (β x)
      ((Radix.code (U x)).symm (a x))) := by
  have q := h.pointDecode a ca ha
  have e := (v.pairing cr hr).choicesTest q cβ sβ hw ck
  exact e.congr fun x => by rw [hs x]

theorem Visible.shearDestinationAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cβ : Calc Γ β) (sβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (m x+1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val))
    (S : ∀ x, Layer (I x))
    (hs : ∀ x, S x = pairPlan (Grid.Clock.pairs (fun i => (P x i (r x)).combine))) :
    Calc Γ (fun x => (Radix.code (U x) (next (S x)
      ((Radix.code (U x)).symm (a x)) (codeDecode (k x)))).val) := by
  have q := h.pointDecode a ca ha
  have d := q.move (v.pairing cr hr) cβ sβ hw ck
  apply (d.number ha).congr
  intro x
  rw [hs x]

end BSV2.RAM.Gen.Atlas
