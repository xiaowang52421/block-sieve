import BSV2.LunaRateVDenseBankPages
import BSV2.LunaSelectVDenseCall
import BSV2.LunaMovesVDenseCalc

/-! Generate all required width pages in a single task, preserving the
previous memory prefix and allowing later writes above the bank. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open BSV2.RAM
open BSV2.RAM.Gen (Scope Link Read)
open BSV2.Appendix.Gen.Emit (Task QuickArgs Wide Budget)
noncomputable section
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {X : Type} {Γ : BSV2.RAM.Gen.Scope X} {t V g : X → ℕ}

theorem dense_fill_task (ht : BSV2.RAM.Gen.Read Γ t) (hf : ∀ x, Γ.free x ≤ t x)
    (cv : BSV2.RAM.Gen.Calc Γ V) (hv : ∀ x, 0 < V x)
    (cg : BSV2.RAM.Gen.Calc Γ g) (sg : BSV2.Appendix.Gen.Emit.Short Γ.toFrame g) :
    Task Γ.toFrame V (fun x w =>
      (∀ j < t x, w j = Γ.mem x j) ∧
      ∀ w', (∀ j < t x+U.bankWords (denseK (g x) (V x)), w' j=w j) →
        U.Pages (t x) (denseK (g x) (V x)) w') := by
  apply Task.withCalc (denseK_calc cg sg cv hv) ht hf (fun x => hv x)
  intro Y Δ f p hk ht' _ hm
  let K := fun y : Y => denseK (g (f y)) (V (f y))
  let B := fun y : Y => max (t (f y)+U.bankWords (K y))
    (ceiling (t (f y)) U.factor (K y) U.degree)
  let T := fun y : Y => U.sharpDuration (K y)
  have hB : Wide Δ.toFrame B :=
    ((ht'.wide.add (p.wide (dense_bank_wide U cg sg cv hv))).max
      (p.wide (dense_ceiling_wide U cg sg cv hv ht.wide)))
  have hT : Budget Δ.toFrame (V ∘ f) T :=
    (dense_sharp_budget U sg hv).map p.toLive
  have ha : QuickArgs Δ.toFrame (fun y => [U.tag,K y,U.factor,t (f y)]) :=
    .cons (.const _) (.cons hk.query (.cons (.const _) (.cons ht'.query .nil)))
  refine Task.invoke (B:=B) (T:=T) U.fill ha (fun y => hv (f y)) hB hT (fun y => ?_)
  obtain ⟨w,hw,hw',hp⟩ := U.fill_sharp (Δ.regs y) (Δ.mem y)
    (t:=t (f y)) (K:=K y) (le_max_left _ _) (le_max_right _ _)
  refine ⟨w,hw,?_,?_⟩
  · intro j hj
    exact (hw' j (Or.inl hj)).trans (hm y j hj)
  · intro w' he
    exact UniformShear.Pages.agree U hp he

end
end BSV2.Appendix.Gen.Emit.Bank

