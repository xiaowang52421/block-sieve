import BSV2.LunaEdgesPlateDefs

/-! The nested edge scan on complete physical plates. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open Finset
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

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
    (P : Layer ((engine p d b).grid z)) (β : ℕ)
    (M : Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum adj z P β M S D = fun g o l =>
      if adj then Row.edgeReverse (code z) P β M S (fun i => D g i l) o
      else Row.edgeForward (code z) P β M S (fun i => D g i l) o := by
  cases adj <;> funext g o l
  all_goals
    unfold edgePlateSum
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,edgePlateStep,
      Bool.false_eq_true,ite_false,ite_true,BSV2.RAM.Main.Job.WideJob.scatter,Row.edgeForward,Row.edgeReverse]
    apply sum_congr rfl
    intro a _
    by_cases ha : (code z).symm a ∈ S
    · simp only [ha,ite_true]
      apply sum_congr rfl
      intro w _
      exact luna_choices_ite
    · simp only [ha,ite_false]

theorem edgePlateSum_forward (z : WideJob p d b)
    (P : Layer ((engine p d b).grid z)) (β : ℕ)
    (M : Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum false z P β M S D =
      fun g o l => Row.edgeForward (code z) P β M S (fun i => D g i l) o := by
  exact edgePlateSum_eq false z P β M S D

theorem edgePlateSum_reverse (z : WideJob p d b)
    (P : Layer ((engine p d b).grid z)) (β : ℕ)
    (M : Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum true z P β M S D =
      fun g o l => Row.edgeReverse (code z) P β M S (fun i => D g i l) o := by
  exact edgePlateSum_eq true z P β M S D

end
end BSV2.RAM.Main.Job.WideJob













