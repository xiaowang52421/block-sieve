import BSV2.LunaSectionVisible

/-! Entry generation from independently supplied plans and maps. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U} {Y : ∀ x, Address (I x)}
  {j k : ∀ x, Fin (Q x).natDegree}

theorem Visible.sectionMonoMap (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cj : Calc Γ (fun x => (j x).val)) (ck : Calc Γ (fun x => (k x).val))
    (S : ∀ x, Layer (I x))
    (M : ∀ x, Row.Op (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, S x = Mono.plan (fun i => (P x i (r x)).asMono))
    (hm : ∀ x, M x = (E.basis x).expandMatrix
      (Tensor.product (Mono.axes (fun i => (P x i (r x)).asMono)))) :
    Calc Γ (fun x => (M x ((S x).mono (Y x), j x) (Y x, k x)).val) := by
  have hp := sectionPointOfPlans (h:=h) (Y:=Y)
    (fun x i => (P x i (r x)).asMono) S hs (v.monoPoint y cr hr)
  have he : ∀ x, (S x).mono (Y x) =
      (Mono.parallel (fun i => (P x i (r x)).asMono)).perm (Y x) :=
    fun x => congrArg (fun T : Layer (I x) => T.mono (Y x)) (hs x)
  apply (v.parallelEntryCalc hp cr hr cj ck he).congr
  intro x
  rw [hm x]

end BSV2.RAM.Gen.Atlas
