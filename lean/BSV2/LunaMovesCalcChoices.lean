import BSV2.LunaMovesCalcSelected

/-! Assemble the numerical tests into the canonical successor filter. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit BSV2.SparseCount
variable {X : Type} {Γ : Scope X} {g β : X → ℕ}
  {I : ∀ x, Fin (g x) → Type} [∀ x i, DecidableEq (I x i)]
  {P : ∀ x, Layer (I x)} {u : ∀ x, Address (I x)}
  {k : ∀ x, Fin ((g x + 1)^(β x))}

theorem Detect.moveChoicesOf
    (hgood : Detect Γ (fun x => (P x).good (β x) (u x) (next (P x) (u x) (codeDecode (k x)))))
    (hshear : Detect Γ (fun x => (P x).shear = true))
    (hadj : Detect Γ (fun x => CodeAdjacent (codeDecode (k x))))
    (hsel : Detect Γ (fun x => SelectedChanges (P x) (u x) (codeDecode (k x))))
    (hnone : Detect Γ (fun x => ∀ j : Fin (β x), codeDecode (k x) j = none)) :
    Detect Γ (fun x => codeDecode (k x) ∈ choices (P x) (β x) (u x)) := by
  classical
  have ht : Detect Γ (fun x => if (P x).shear then
      CodeAdjacent (codeDecode (k x)) ∧ SelectedChanges (P x) (u x) (codeDecode (k x))
      else ∀ j : Fin (β x), codeDecode (k x) j = none) := by
    apply (((hshear.and (hadj.and hsel)).neg).and ((hshear.neg.and hnone).neg)).neg.congr
    intro x
    cases (P x).shear <;> simp
  exact (hgood.and ht).congr fun x =>
    (mem_choices_adjacent_iff (P:=P x) (x:=u x) (b:=β x) (c:=codeDecode (k x))).symm

theorem Detect.moveChoices (cg : Calc Γ g) (hg : Short Γ.toFrame g)
    (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (k : ∀ x, Fin ((g x + 1)^(β x))) (ck : Calc Γ (fun x => (k x).val))
    (P : ∀ x, Layer (I x)) (u : ∀ x, Address (I x))
    (hgood : Detect Γ (fun x => (P x).good (β x) (u x) (next (P x) (u x) (codeDecode (k x)))))
    (hshear : Detect Γ (fun x => (P x).shear = true))
    (hchange : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (hi : ∀ y, i y < g (f y)) →
        Detect Δ (fun y =>
          (P (f y)).move ⟨i y, hi y⟩ (u (f y) ⟨i y, hi y⟩) ≠ u (f y) ⟨i y, hi y⟩)) :
    Detect Γ (fun x => codeDecode (k x) ∈ choices (P x) (β x) (u x)) :=
  Detect.moveChoicesOf hgood hshear (Detect.moveAdjacent cg cβ hβ hw k ck)
    (Detect.moveSelected cg hg cβ hβ hw k ck P u hchange)
    (Detect.moveAllNone cg cβ hβ hw k ck)

end BSV2.RAM.Gen
