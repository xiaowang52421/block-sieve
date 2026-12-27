import BSV2.LunaSelectGenericShearCoeff
import BSV2.LunaSelectGenericMono

/-! One interface for the normal-edge test, destination and coefficient. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r β e : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {b : ℕ}

structure NormalAnswer (Γ : Scope A) (U : ∀ x, Radix.Letters (I x))
    (S : ∀ x, Layer (I x)) (M : ∀ x, Row.Op (I x) (e x) (ZMod b))
    (β : A → ℕ) (a : ∀ x, Fin (Fintype.card (Address (I x))))
    (k : ∀ x, Fin ((m x+1)^(β x))) : Prop where
  test : Detect Γ (fun x => codeDecode (k x) ∈ choices (S x) (β x)
    ((Radix.code (U x)).symm (a x)))
  dest : Calc Γ (fun x => (Radix.code (U x) (next (S x)
    ((Radix.code (U x)).symm (a x)) (codeDecode (k x)))).val)
  coefficient : (∀ x, codeDecode (k x) ∈ choices (S x) (β x) ((Radix.code (U x)).symm (a x))) →
    ∀ j l : ∀ x, Fin (e x), Calc Γ (fun x => (j x).val) → Calc Γ (fun x => (l x).val) →
      Calc Γ (fun x => (M x (next (S x) ((Radix.code (U x)).symm (a x)) (codeDecode (k x)),j x)
        ((Radix.code (U x)).symm (a x),l x)).val)

variable {Q : A → (ZMod b)[X]} {E : Ext Γ Q} [Fact (1<b)]
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {U : ∀ x, Radix.Letters (I x)} {h : Atlas Γ U}
  {a : ∀ x, Fin (Fintype.card (Address (I x)))}
  {k : ∀ x, Fin ((m x+1)^(β x))}

theorem Visible.shearAnswerAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cβ : Calc Γ β) (sβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (m x+1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val))
    (S : ∀ x, Layer (I x)) (M : ∀ x, Row.Op (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, S x = pairPlan (Grid.Clock.pairs (fun i => (P x i (r x)).combine)))
    (hm : ∀ x, M x = (shearStep (Grid.Clock.pairs (fun i => (P x i (r x)).combine))
      (E.basis x)).act) : NormalAnswer Γ U S M β a k :=
  ⟨v.shearCandidateAt ca ha cr hr cβ sβ hw ck S hs,
    v.shearDestinationAt ca ha cr hr cβ sβ hw ck S hs,
    fun hc _ _ cj cl => v.shearCoefficientAt S M hs hm hc cj cl⟩

theorem Visible.monoAnswerAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (ck : Calc Γ (fun x => (k x).val))
    (S : ∀ x, Layer (I x)) (M : ∀ x, Row.Op (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, S x = Mono.plan (fun i => (P x i (r x)).asMono))
    (hm : ∀ x, M x = (E.basis x).expandMatrix
      (Tensor.product (Mono.axes (fun i => (P x i (r x)).asMono)))) : NormalAnswer Γ U S M β a k := by
  have hn : ∀ x, (S x).shear = false := fun x => by rw [hs x]; rfl
  have he : ∀ x, next (S x) ((Radix.code (U x)).symm (a x)) (codeDecode (k x)) =
      (S x).mono ((Radix.code (U x)).symm (a x)) := fun x => by simp [next, hn x]
  refine ⟨v.monoCandidateAt ck S hn _, ?_, ?_⟩
  · exact (v.monoDestinationAt ca ha cr hr S hs).congr fun x => by rw [he x]
  intro _ j l cj cl
  exact (v.monoCoefficientAt ca ha cr hr S M hs hm cj cl).congr fun x => by rw [he x]

end BSV2.RAM.Gen.Atlas
