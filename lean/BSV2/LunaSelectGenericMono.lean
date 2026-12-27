import BSV2.LunaSelectGenericShear
import BSV2.LunaSectionChoice
import BSV2.LunaSectionMapsGen

/-! A monomial layer admits only the zero code, and its destination and
expanded coefficient are generated from the visible tick. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U}
  {a : ∀ x, Fin (Fintype.card (Address (I x)))}
  {k : ∀ x, Fin ((m x+1)^(β x))}
  {j l : ∀ x, Fin (Q x).natDegree}

omit [Fact (1<b)] in
theorem Visible.monoCandidateAt (_v : h.Visible E n P)
    (ck : Calc Γ (fun x => (k x).val)) (S : ∀ x, Layer (I x))
    (hs : ∀ x, (S x).shear = false) (Y : ∀ x, Address (I x)) :
    Detect Γ (fun x => codeDecode (k x) ∈ choices (S x) (β x) (Y x)) := by
  apply (ck.test (.const 0)).congr
  intro x
  exact (sectionMono_choiceIndex (S x) (hs x) (Y x) (k x)).symm

omit [∀ x i, DecidableEq (I x i)] [Fact (1<b)] in
theorem Visible.monoDestinationAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (S : ∀ x, Layer (I x))
    (hs : ∀ x, S x = Mono.plan (fun i => (P x i (r x)).asMono)) :
    Calc Γ (fun x => (Radix.code (U x) ((S x).mono ((Radix.code (U x)).symm (a x)))).val) := by
  have d := v.monoPoint (h.pointDecode a ca ha) cr hr
  apply (d.number ha).congr
  intro x
  rw [hs x]
  rfl

theorem Visible.monoCoefficientAt (v : h.Visible E n P)
    (ca : Calc Γ (fun x => (a x).val))
    (ha : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (S : ∀ x, Layer (I x)) (M : ∀ x, Row.Op (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, S x = Mono.plan (fun i => (P x i (r x)).asMono))
    (hm : ∀ x, M x = (E.basis x).expandMatrix
      (Tensor.product (Mono.axes (fun i => (P x i (r x)).asMono))))
    (cj : Calc Γ (fun x => (j x).val)) (cl : Calc Γ (fun x => (l x).val)) :
    Calc Γ (fun x => (M x ((S x).mono ((Radix.code (U x)).symm (a x)), j x)
      ((Radix.code (U x)).symm (a x), l x)).val) :=
  v.sectionMonoMap (h.pointDecode a ca ha) cr hr cj cl S M hs hm

end BSV2.RAM.Gen.Atlas
