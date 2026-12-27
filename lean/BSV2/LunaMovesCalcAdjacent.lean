import BSV2.LunaMovesCalcTests
import BSV2.LunaMovesAdjacent

/-! Adjacent tests on the numerical digits of a code. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit BSV2.SparseCount
variable {X : Type} {Γ : Scope X} {g β a d : X → ℕ}

def moveStep (a d : ℕ) : Prop := d = 0 ∨ (0 < a ∧ a < d)

theorem codeStep_fin_iff {G : ℕ} (a d : Fin (G + 1)) :
    CodeStep (finSuccEquiv G a) (finSuccEquiv G d) ↔ moveStep a.val d.val := by
  induction a using Fin.cases with
  | zero =>
    induction d using Fin.cases with
    | zero => simp [CodeStep, moveStep]
    | succ d => simp [CodeStep, moveStep]
  | succ a =>
    induction d using Fin.cases with
    | zero => simp [CodeStep, moveStep]
    | succ d => simp [CodeStep, moveStep]

theorem codeStep_decode_iff {G b : ℕ} (k : Fin ((G + 1)^b)) (a d : Fin b) :
    CodeStep (codeDecode k a) (codeDecode k d) ↔
      moveStep (moveDigit G k.val a.val) (moveDigit G k.val d.val) := by
  rw [codeDecode_digit, codeDecode_digit]
  exact codeStep_fin_iff _ _

theorem Detect.moveStepTest (ca : Calc Γ a) (cd : Calc Γ d) :
    Detect Γ (fun x => moveStep (a x) (d x)) := by
  have h : Detect Γ (fun x => d x ≠ 0 ∧ ¬ (0 < a x ∧ a x < d x)) :=
    (cd.test (.const 0)).neg.and (((Calc.const 0).less ca).and (ca.less cd)).neg
  exact h.neg.congr fun _ => by unfold moveStep; tauto

theorem codeAdjacent_decode_iff {G b : ℕ} (k : Fin ((G + 1)^b)) :
    CodeAdjacent (codeDecode k) ↔
      ∀ j < b - 1, moveStep (moveDigit G k.val j) (moveDigit G k.val (j + 1)) := by
  constructor
  · intro h j hj
    have hj' : j + 1 < b := by omega
    have hj'' : j < b := by omega
    have hs : CodeStep (codeDecode k ⟨j, hj''⟩) (codeDecode k ⟨j+1, hj'⟩) := by
      simpa only [CodeAdjacent, hj', ↓reduceDIte] using h ⟨j, hj''⟩
    exact (codeStep_decode_iff k ⟨j, hj''⟩ ⟨j+1, hj'⟩).mp hs
  · intro h j
    split
    · rename_i hj
      exact (codeStep_decode_iff k j ⟨j.val+1, hj⟩).mpr (h j.val (by omega))
    · trivial

theorem Detect.moveAdjacent (cg : Calc Γ g) (cβ : Calc Γ β)
    (hβ : Short Γ.toFrame β) (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (k : ∀ x, Fin ((g x + 1)^(β x))) (ck : Calc Γ (fun x => (k x).val)) :
    Detect Γ (fun x => CodeAdjacent (codeDecode (k x))) := by
  have hn : Short Γ.toFrame (fun x => β x - 1) := hβ.mono fun _ => Nat.sub_le ..
  have hs : Detect Γ (fun x => ∃ j < β x - 1,
      ¬ moveStep (moveDigit (g x) (k x).val j) (moveDigit (g x) (k x).val (j+1))) := by
    apply (cβ.sub (.const 1)).some hn
    intro Y Δ f p j cj hj
    have hj₁ : ∀ y, j y + 1 ≤ β (f y) := fun y => by have := hj y; omega
    have a := (cg.scope p).moveDigit (p.short hβ) (p.wide hw) (ck.scope p) cj
      (fun y => (hj₁ y).trans' (Nat.le_add_right ..))
    have d := (cg.scope p).moveDigit (p.short hβ) (p.wide hw) (ck.scope p)
      (cj.add (.const 1)) hj₁
    exact (Detect.moveStepTest a d).neg
  apply hs.neg.congr
  intro x
  rw [codeAdjacent_decode_iff]
  push Not
  rfl

end BSV2.RAM.Gen

