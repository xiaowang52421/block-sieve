import BSV2.GenGridMatching
import BSV2.AppendixGridMirrorScan

/-! Find the incoming edge from forward encodings. The search only ranges over a single short alphabet. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

theorem link_eq {L : Type} {s : ℕ} (C : L ≃ Fin s) (T : Match L) (u v : L) :
    encoded C T u = (C v).val+1 ↔ T.get u=some v := by
  cases h : T.get u with
  | none => simp [encoded,h]
  | some a =>
    simp only [encoded,h,Nat.add_right_cancel_iff,Option.some.injEq]
    exact ⟨fun e => C.injective (Fin.ext e),fun e => congrArg (fun z => (C z).val) e⟩

def Edges (D : Book Γ J) (M : ∀ x, Match (J x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃k : ∀ y, J (f y)⦄, (D.scope t).Known k →
      Calc Δ (fun y => encoded (D.key (f y)) (M (f y)) (k y))

theorem Edges.head (h : Edges D M) (hi : D.Known i) :
    Detect Γ (fun x => primary (M x) (i x)) := by
  have q : D.Maybe (fun x => predecessor (M x) (i x)) := by
    apply D.find
    intro B Δ f t k ck
    exact ((h t ck).test ((hi.calc.scope t).add (.const 1))).congr
      fun y => (link_eq _ _ _ _).trans predecessor_iff.symm
  exact q.blank.congr fun _ => predecessor_none

theorem Edges.none (h : Edges D M) (hi : D.Known i) :
    Detect Γ (fun x => (M x).get (i x)=Option.none) := by
  apply ((h (.refl _) hi).test (.const 0)).congr
  intro x
  cases e : (M x).get (i x) <;> simp [encoded,e]

end BSV2.RAM.Gen
