import BSV2.LunaSelectGenericShear
import BSV2.LunaSectionShearEntry

/-! The expanded coefficient on an accepted shear edge is a Kronecker delta. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U} {a : ∀ x, Fin (Fintype.card (Address (I x)))}
  {k : ∀ x, Fin ((m x+1)^(β x))}
  {j l : ∀ x, Fin (Q x).natDegree}

theorem Visible.shearCoefficientAt (_v : h.Visible E n P)
    (S : ∀ x, Layer (I x)) (M : ∀ x, Row.Op (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, S x = pairPlan (Grid.Clock.pairs (fun i => (P x i (r x)).combine)))
    (hm : ∀ x, M x = (shearStep (Grid.Clock.pairs (fun i => (P x i (r x)).combine))
      (E.basis x)).act)
    (hc : ∀ x, codeDecode (k x) ∈ choices (S x) (β x) ((Radix.code (U x)).symm (a x)))
    (cj : Calc Γ (fun x => (j x).val)) (cl : Calc Γ (fun x => (l x).val)) :
    Calc Γ (fun x => (M x (next (S x) ((Radix.code (U x)).symm (a x)) (codeDecode (k x)), j x)
      ((Radix.code (U x)).symm (a x), l x)).val) := by
  apply (((cj.test cl).ite (.const 1) (.const 0))).congr
  intro x
  rw [hm x, hs x]
  have ht := hc x
  rw [hs x] at ht
  rw [BSV2.RAM.Main.Job.WideJob.section_shear_choice_entry (E.basis x) _ ht]
  by_cases he : j x = l x
  · simp [he, ZMod.val_one]
  · have hv : (j x).val ≠ (l x).val := fun e => he (Fin.ext e)
    simp [he, hv]

end BSV2.RAM.Gen.Atlas
