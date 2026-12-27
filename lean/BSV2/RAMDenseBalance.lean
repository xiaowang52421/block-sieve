import BSV2.RAMDenseFinite

/-! Use a resolution independently of the driver denominator. A dense
program is affordable whenever the driver exponent is at most twice the balance exponent. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

variable [Fact p.Prime] {a : ℕ → ℕ} {F : Provider (p^(d+1))}

theorem budget (ha : ∀ᶠ n in atTop, 0<a n)
    (hf : ∀ᶠ n in atTop, F.alpha n ≤ 1 ∧ F.alpha n ≤ 2*(1/(a n:ℝ))) :
    Budgeted a 102 (layerTime (WideJob.rate F 1 a)) := by
  let C := coeff (RowMem.factor (p^(d+1)))
  refine ⟨C*8,?_⟩
  filter_upwards [ha,hf,parameter_eventually,resolution_eventually,Seed.ready p,
    enough_frequencies 3] with n hp hv hl hr hs he
  have hz : Resolution n (resolution a n) := hr 1 (a n) hp hp
  have g := hs _ _ hl hz
  have hh := finite F g (he _ _ _ _ (g.design d) hz hl) hv.1
  have hb := resolution_bound hp hz hv.2
  refine hh.trans ?_
  change (C:ℝ)*resolution a n*weight n (F.alpha n) ≤ _
  calc
    _ = C*((resolution a n:ℝ)*(H n:ℝ)^F.alpha n)*(ell n:ℝ)^102 := by unfold weight; ring
    _ ≤ C*(8*rateScale a n)*(ell n:ℝ)^102 := by gcongr
    _ = _ := by push_cast; ring

theorem program (b : ℕ) (v : F.Valid) (ha : ∀ᶠ n in atTop, 0<a n)
    (hf : ∀ᶠ n in atTop, F.alpha n ≤ 1 ∧ F.alpha n ≤ 2*(1/(a n:ℝ))) :
    LongProgram p d b a := by
  obtain ⟨B,hB⟩ := WideJob.dense_layers b v 1 a
  exact ⟨B,_,_,layer_add (mask_budget p ha) (budget (F:=F) ha hf),
    hB false 11 (by decide),hB false 12 (by decide),hB true 11 (by decide)⟩

end

end BSV2.RAM.Main.Job.Dense
