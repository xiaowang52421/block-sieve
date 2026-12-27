import BSV2.GenSelectIndex

/-! Reindex a decidable subtype using the increasing ranks of
its members. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

theorem Book.filtered [∀ x, Fintype (I x)] (D : Book Γ I) (P : ∀ x, I x → Prop)
    (h : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i → Detect Δ (fun y => P (f y) (i y))) :
    ∃ V : Book Γ (fun x => {i // P x i}), V.Sends D (fun _ => Subtype.val) := by
  classical
  let S x := Finset.univ.filter (P x)
  have e x i : i ∈ S x ↔ P x i := by simp [S]
  have z : D.Chosen S := by
    intro B Δ f t i hi
    exact (h t hi).congr fun y => (e _ _).symm
  let toS (x : A) : {i // P x i} ≃ ↥(S x) :=
    ⟨fun i => ⟨i.val,(e x i.val).mpr i.property⟩,fun i => ⟨i.val,(e x i.val).mp i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let V : Book Γ (fun x => {i // P x i}) :=
    ⟨z.book.size,fun x => (toS x).trans (z.book.key x),z.book.count,z.book.short⟩
  refine ⟨V,?_⟩
  intro B Δ f t i hi
  exact z.includeVal t (i:=fun y => toS (f y) (i y)) hi

end BSV2.RAM.Gen
