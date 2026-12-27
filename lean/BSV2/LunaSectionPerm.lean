import BSV2.LunaScaleMonomial

/-! Address transport through an independently identified monomial plan. -/
namespace BSV2.RAM.Gen.Atlas
open Appendix.Gen.Emit BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {h : Atlas Γ U} {Y : ∀ x, Address (I x)}
  {E : A → Type} [∀ x, CommRing (E x)]

theorem sectionPointOfPlans (T : ∀ x i, Mono (I x i) (E x))
    (S : ∀ x, Layer (I x)) (hs : ∀ x, S x = Mono.plan (T x))
    (hp : h.Point (fun x => (Mono.parallel (T x)).perm (Y x))) :
    h.Point (fun x => (S x).mono (Y x)) := by
  have he : (fun x => (S x).mono (Y x)) =
      (fun x => (Mono.parallel (T x)).perm (Y x)) :=
    funext fun x => congrArg (fun P : Layer (I x) => P.mono (Y x)) (hs x)
  exact he.symm ▸ hp

end BSV2.RAM.Gen.Atlas


