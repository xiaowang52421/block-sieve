import BSV2.LunaMovesSectionChoices

/-! Transfer the coefficient formula along an equality of steps. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.SparseCount BSV2.Tensor
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable section

theorem lunaShearChoiceEntry_of_eq (W : PowerVec R E e) (P : Pairs I)
    (S : Row.Step I e R) (he : S = shearStep P W)
    {β : ℕ} {y : Address I} {k : Fin ((G+1)^β)}
    (hc : codeDecode k ∈ choices S.plan β y) (j l : Fin e) :
    S.act (SparseCount.next S.plan y (codeDecode k),j) (y,l) = if j=l then 1 else 0 := by
  subst S
  exact section_shear_choice_entry W P hc j l

end
end BSV2.RAM.Main.Job.WideJob
