import BSV2.LunaMovesNormal
import BSV2.LunaMovesCalcChoices

/-! Normal successors and the canonical filter for an actual forward shear. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Sync Tensor SparseCount
variable {A : Type} {Γ : Scope A} {m β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {h : Atlas Γ U}
  {T : ∀ x i, Match (I x i)} {Y : ∀ x, Address (I x)}
  {k : ∀ x, Fin ((m x + 1)^(β x))}

theorem Atlas.Pairing.choicesTest (v : h.Pairing T) (q : h.Point Y)
    (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (m x + 1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val)) :
    Detect Γ (fun x => codeDecode (k x) ∈ choices (pairPlan (pairs (T x))) (β x) (Y x)) := by
  classical
  let P x := pairPlan (pairs (T x))
  have q' : h.Point (fun x => SparseCount.next (P x) (Y x) (codeDecode (k x))) :=
    q.move v cβ hβ hw ck
  have hg : Detect Γ (fun x => (P x).good (β x) (Y x)
      (SparseCount.next (P x) (Y x) (codeDecode (k x)))) := by
    apply ((v.normalTest q cβ).and (v.normalTest q' cβ)).congr
    intro x

    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hx, pairPlan_next_link _ _ _, hy⟩
    · intro hh
      exact ⟨hh.1, hh.2.2⟩
  have hs : Detect Γ (fun x => (P x).shear = true) := by
    have ht : Detect Γ (fun _ : A => (1:ℕ)=1) := (Calc.const 1).test (.const 1)
    exact ht.congr fun _ => by simp [P, pairPlan]
  apply Detect.moveChoices h.count h.short cβ hβ hw k ck P Y hg hs
  intro B Δ f t i ci hi
  let j : ∀ y, Fin (m (f y)) := fun y => ⟨i y, hi y⟩
  exact v.changeTest q t (j:=j) ci

end BSV2.RAM.Gen

