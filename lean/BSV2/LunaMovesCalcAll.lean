import BSV2.LunaMovesCalcAdjacent

/-! Bounded tests of the digits of a numerical code. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit BSV2.SparseCount
variable {X : Type} {Γ : Scope X} {n : X → ℕ} {P : X → ℕ → Prop}

theorem Detect.forallLt (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (h : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) → Detect Δ (fun y => P (f y) (i y))) :
    Detect Γ (fun x => ∀ i < n x, P x i) := by
  classical
  have bad : Detect Γ (fun x => ∃ i < n x, ¬ P x i) := by
    apply cn.some hn
    intro Y Δ f p i ci hi
    exact (h p ci hi).neg
  exact bad.neg.congr fun _ => by push Not; rfl

theorem codeDecode_all_none_iff {G b : ℕ} (k : Fin ((G + 1)^b)) :
    (∀ j < b, moveDigit G k.val j = 0) ↔ ∀ j : Fin b, codeDecode k j = none := by
  constructor
  · intro h j
    exact (codeDecode_none k j).mpr (h j.val j.isLt)
  · intro h j hj
    exact (codeDecode_none k ⟨j, hj⟩).mp (h ⟨j, hj⟩)

theorem Detect.moveAllNone {g β : X → ℕ}
    (cg : Calc Γ g) (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (k : ∀ x, Fin ((g x + 1)^(β x))) (ck : Calc Γ (fun x => (k x).val)) :
    Detect Γ (fun x => ∀ j : Fin (β x), codeDecode (k x) j = none) := by
  have h : Detect Γ (fun x => ∀ j < β x, moveDigit (g x) (k x).val j = 0) := by
    apply Detect.forallLt cβ hβ
    intro Y Δ f p j cj hj
    exact ((cg.scope p).moveDigit (p.short hβ) (p.wide hw) (ck.scope p) cj
      (fun y => (hj y).le)).test (.const 0)
  exact h.congr fun x => codeDecode_all_none_iff (k x)

end BSV2.RAM.Gen

