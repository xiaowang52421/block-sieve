import BSV2.LunaMovesPolySchool
import BSV2.AppendixClipped

/-! The schoolbook pair addresses are quick queries of short control values. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit
variable {A : Type} {Γ : BSV2.Appendix.Gen.Emit.Frame A} {W u o j : A → ℕ}

theorem schoolPairs_query (hw : Brief Γ W) (hu : Brief Γ u) (ho : Brief Γ o)
    (hj : Brief Γ j) :
    Brief Γ (fun x => (schoolPairs (W x) (u x) (o x) (j x)).1) ∧
      Brief Γ (fun x => (schoolPairs (W x) (u x) (o x) (j x)).2) := by
  let p := fun x => o x / (2*u x)
  let d := fun x => o x % (2*u x)
  have hu' := (Brief.const (Γ:=Γ) 2).mul hu
  have hp : Brief Γ p := ho.div hu'.num
  have hd : Brief Γ d := ho.mod hu'.num
  have hdj : Brief Γ (fun x => d x-j x) := hd.sub hj.num
  have hc : Test Γ (fun x => j x < u x ∧ j x ≤ d x ∧ d x-j x < u x) :=
    (hj.num.less hu.num).and ((hj.num.le hd.num).and (hdj.num.less hu.num))
  have h₁ : Brief Γ (fun x => p x*u x+j x) := (hp.mul hu).add hj
  have h₂ : Brief Γ (fun x => p x*u x+(d x-j x)) := (hp.mul hu).add hdj
  have s₁ : Short Γ (fun x => if j x < u x ∧ j x ≤ d x ∧ d x-j x < u x
      then p x*u x+j x else W x) :=
    (h₁.short.max hw.short).mono (fun x => by
      split
      · exact le_max_left _ _
      · exact le_max_right _ _)
  have s₂ : Short Γ (fun x => if j x < u x ∧ j x ≤ d x ∧ d x-j x < u x
      then p x*u x+(d x-j x) else W x) :=
    (h₂.short.max hw.short).mono (fun x => by
      split
      · exact le_max_left _ _
      · exact le_max_right _ _)
  constructor
  · refine (show Brief Γ _ from ⟨hc.choose h₁.num hw.num,s₁⟩).congr ?_
    intro x
    dsimp only [schoolPairs,p,d]
    split <;> rfl
  · refine (show Brief Γ _ from ⟨hc.choose h₂.num hw.num,s₂⟩).congr ?_
    intro x
    dsimp only [schoolPairs,p,d]
    split <;> rfl

end BSV2.Appendix.Product.Tape

