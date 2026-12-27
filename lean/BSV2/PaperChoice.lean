import BSV2.PaperAdaptive
import BSV2.LunaScaleSharpBalance
import BSV2.LunaSpaceRationalRange

/-! The resolution actually chosen from the verified denominator, including the exact floor, ceiling and strict factor of two for reciprocal-integer exponents. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open AtResolution

theorem choice {a : ℕ → ℕ} {e : Expr} (h : Denominator a e)
    (ha : ∀ᶠ n in atTop, 4 ≤ a n) :
    Preparation.Executes a e ∧
    ∀ᶠ n in atTop,
      let d := ⌊Real.logb 2 (H n:ℝ) / (a n:ℝ)⌋₊
      let S := RAM.resolution a n
      Cost.shift n 1 (a n) = d ∧ S = ⌈(n.sqrt:ℝ) / (2:ℝ)^d⌉₊ ∧ PaperRange n S ∧
      (2:ℝ)^d ≤ (H n:ℝ)^(1/(a n:ℝ)) ∧ (H n:ℝ)^(1/(a n:ℝ)) < 2*(2:ℝ)^d := by
  refine ⟨Preparation.executes h,?_⟩
  filter_upwards [ha] with n hn
  have hp : 0 < a n := by omega
  have hs := shift_eq_floor_logb n (a n)
  have hg : (groupSize n 1 (a n):ℝ) = (2:ℝ)^⌊Real.logb 2 (H n:ℝ) / (a n:ℝ)⌋₊ := by
    rw [groupSize,hs,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨hs,?_,paperRange_balanced hp (by omega) n,?_⟩
  · rw [RAM.resolution,balanced_eq_ceil_div,hg]
  · rw [← hg]
    exact sharp_group_bounds n _ hp

theorem adaptive_choice {A : Appendix.Gen.Machines b} (D : Appendix.Gen.Suite A) :
    let a := Cost.den D.slow.registry.spent
    Preparation.Executes a (adaptive D.slow) ∧
    ∀ᶠ n in atTop,
      let d := ⌊Real.logb 2 (H n:ℝ) / (a n:ℝ)⌋₊
      let S := RAM.resolution a n
      Cost.shift n 1 (a n) = d ∧ S = ⌈(n.sqrt:ℝ) / (2:ℝ)^d⌉₊ ∧ PaperRange n S ∧
      (2:ℝ)^d ≤ (H n:ℝ)^(1/(a n:ℝ)) ∧ (H n:ℝ)^(1/(a n:ℝ)) < 2*(2:ℝ)^d :=
  choice (adaptive_den D.slow) ((den_to_top _).eventually (eventually_ge_atTop 4))

end BSV2.Paper
