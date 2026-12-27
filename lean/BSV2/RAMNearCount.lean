import BSV2.RAMNearPower

/-! The same finite layer schedule is used for every positive slack. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

variable [Fact p.Prime] {F : Provider (p^(d+1))}

def Suitable (F : Provider b) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, F.alpha n ≤ 1 ∧ F.alpha n ≤ 1/2+δ

theorem dense_bound (q : Suitable F) :
    Fits (layerTime (WideJob.rate F 1 four)) := by
  let C := Dense.coeff (RowMem.factor (p^(d+1)))
  refine absorb fun δ hd => ⟨C*8,102,?_⟩
  filter_upwards [q δ hd,parameter_eventually,resolution_eventually,Seed.ready p,
    enough_frequencies 3] with n hv hl hr hs he
  have hz : Resolution n (resolution four n) := hr 1 4 (by decide) (by decide)
  have g := hs _ _ hl hz
  have hh := Dense.finite F g (he _ _ _ _ (g.design d) hz hl) hv.1
  have hb := payment hz hv.2
  refine hh.trans ?_
  change (C:ℝ)*resolution four n*Dense.weight n (F.alpha n) ≤ _
  calc
    _ = C*((resolution four n:ℝ)*(H n:ℝ)^F.alpha n)*(ell n:ℝ)^102 := by
      unfold Dense.weight
      ring
    _ ≤ C*(8*horizon δ n)*(ell n:ℝ)^102 := by gcongr
    _ = _ := by push_cast; ring

def Schedule (p d b : ℕ) [Fact p.Prime] :=
  ∃ (N : ℕ) (T : ℕ → ℕ), Fits T ∧
    Forwards p d b four N T ∧ Backwards p d b four N T

theorem schedule (b : ℕ) (v : F.Valid) (q : Suitable F) : Schedule p d b := by
  obtain ⟨B,hB⟩ := WideJob.dense_layers b v 1 four
  refine ⟨B,_,?_,forward_layers (hB false 11 (by decide)) (hB false 12 (by decide)),
    backward_layers (hB true 11 (by decide))⟩
  have main := dense_bound q
  have mask := of_budget (mask_budget (a:=four) p
    (Eventually.of_forall fun _ => by norm_num [four]))
  refine (mask.add main).mono (Eventually.of_forall fun n => ?_)
  unfold layerTime
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change maskCost p four n j + WideJob.rate F 1 four n j + 1 ≤ _
  omega

end

end BSV2.RAM.Main.Near
