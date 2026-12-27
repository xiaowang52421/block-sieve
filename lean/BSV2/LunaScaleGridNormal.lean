import BSV2.LunaEdgesGridAt
import BSV2.LunaScaleGridTotal
import BSV2.LunaEdgesReverse

/-! Identify the executed scan with the masked forward or transpose matrix. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
theorem luna_choices_ite {G β : ℕ} {I : Fin G → Type}
    {d₁ d₂ : ∀ i, DecidableEq (I i)} {P : Layer I} {x : Address I} {c : Code G β}
    {h₁ : Decidable (c ∈ @choices G I d₁ P β x)}
    {h₂ : Decidable (c ∈ @choices G I d₂ P β x)}
    {A : Type} {u v : A} :
    @ite A _ h₁ u v = @ite A _ h₂ u v := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim h₁ h₂
  rfl

/-- Evaluation of the plate sum in any pack and lane is the corresponding
    scalar edge scan. -/
theorem edgePlateSum_eq (adj : Bool) (z : WideJob p d b)
    (P : AxisPlan z) (β : ℕ)
    (M : MapAt z)
    (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum adj z P β M S D = fun g o l =>
      if adj then Row.edgeReverse (code z) P β M S (fun i => D g i l) o
      else Row.edgeForward (code z) P β M S (fun i => D g i l) o := by
  cases adj <;> funext g o l
  all_goals
    unfold edgePlateSum
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,edgePlateStep,
      Bool.false_eq_true,ite_false,ite_true,scatter,Row.edgeForward,Row.edgeReverse]
    apply sum_congr rfl
    intro a _
    by_cases ha : (code z).symm a ∈ S
    · simp only [ha,ite_true]
      apply sum_congr rfl
      intro w _
      exact luna_choices_ite
    · simp only [ha,ite_false]

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {src dst loc addr s : X → ℕ}
variable {D : ∀ i, Plate (u i)} {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
variable {U : ∀ i, Finset (AddressAt (u i))}
theorem normalPlate_eq (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (M : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum adj z P β M S D = normalPlate adj z P β M S D := by
  rw [edgePlateSum_eq]
  funext g o l
  unfold normalPlate
  split
  · exact congrFun (Row.edgeReverse_eq (β:=β) (code z) P M S (fun i => D g i l)) o
  exact congrFun (Row.edgeForward_eq (β:=β) (code z) P M S (fun i => D g i l)) o

theorem EdgeSpace.normal [hp : Fact p.Prime] (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U) :
    Accrues Γ u dst loc (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i => normalPlate adj (u i) (P i) (s i) (M i) (U i) (D i)) :=
  (E.total adj N F).congr (fun _ => normalPlate_eq ..)

end
end BSV2.RAM.GridRun.Job.WideJob



