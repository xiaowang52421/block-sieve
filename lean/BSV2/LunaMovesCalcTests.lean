import BSV2.LunaMovesCalcDigit

/-! Tests of the optional axis in a numerical code. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit BSV2.SparseCount
variable {X : Type} {Γ : Scope X} {g β j : X → ℕ}
  {k : ∀ x, Fin ((g x + 1)^(β x))} {i : ∀ x, Fin (g x)}

theorem Detect.moveNone (cg : Calc Γ g) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val)) (cj : Calc Γ j) (hj : ∀ x, j x < β x) :
    Detect Γ (fun x => codeDecode (k x) ⟨j x, hj x⟩ = none) := by
  apply ((cg.moveDigit hβ hw ck cj (fun x => (hj x).le)).test (.const 0)).congr
  intro x
  exact (codeDecode_none (k x) ⟨j x, hj x⟩).symm

theorem Detect.moveSome (cg : Calc Γ g) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val)) (cj : Calc Γ j) (hj : ∀ x, j x < β x)
    (ci : Calc Γ (fun x => (i x).val)) :
    Detect Γ (fun x => codeDecode (k x) ⟨j x, hj x⟩ = some (i x)) := by
  apply ((cg.moveDigit hβ hw ck cj (fun x => (hj x).le)).test (ci.add (.const 1))).congr
  intro x
  exact (codeDecode_some (k x) ⟨j x, hj x⟩ (i x)).symm

theorem Detect.moveAxis (cg : Calc Γ g) (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val)) (ci : Calc Γ (fun x => (i x).val)) :
    Detect Γ (fun x => i x ∈ codeSet (codeDecode (k x))) := by
  have h : Detect Γ (fun x => ∃ j < β x, moveDigit (g x) (k x).val j = (i x).val + 1) := by
    apply cβ.some hβ
    intro Y Δ f p j cj hj
    exact (((cg.scope p).moveDigit (p.short hβ) (p.wide hw) (ck.scope p) cj
      (fun y => (hj y).le)).test ((ci.scope p).add (.const 1)))
  apply h.congr
  intro x
  simp only [codeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨⟨j, hj⟩, (codeDecode_some (k x) ⟨j, hj⟩ (i x)).mpr he⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, j.isLt, (codeDecode_some (k x) j (i x)).mp hj⟩

end BSV2.RAM.Gen
