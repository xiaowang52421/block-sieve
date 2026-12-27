import BSV2.RAMWarmLayers

/-! Sum the dense kernel visits over the actual number of packed rows and
all levels, keeping the density exponent separate from the resolution. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

def weight (n : ℕ) (α : ℝ) := (ell n:ℝ)^102*(H n:ℝ)^α

theorem one_weight (n : ℕ) (ha : 0≤α) : 1≤weight n α :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast ell_pos n))
    (Real.one_le_rpow (one_height n) ha)

theorem axes_factor (hg : G≤2*H n) (ha : 0≤α) (hu : α≤1) :
    ((G:ℝ)+1)^α ≤ 3*(H n:ℝ)^α := by
  apply SparseCount.power_product (by positivity) (by norm_num) (by positivity) _ ha hu
  have := H_pos n
  exact_mod_cast (by omega : G+1≤3*H n)

theorem bands (hg : G≤2*H n) (ha : 0≤α) (hu : α≤1)
    (hc : (H n+3)*k*N*U ≤ B*S) :
    (((H n+3)*(k*denseCap U (ell n) 102 α N G):ℕ):ℝ) ≤
      3*(B:ℝ)*S*weight n α := by
  have h₁ := denseCap_law U (ell n) 102 α N G
  have h₂ := axes_factor hg ha hu
  have h₃ : ((H n:ℝ)+3)*k*N*U ≤ (B:ℝ)*S := by exact_mod_cast hc
  have hw : 0≤weight n α := zero_le_one.trans (one_weight n ha)
  push_cast
  calc
    _ ≤ ((H n:ℝ)+3)*(k*((ell n:ℝ)^102*U*N*(3*(H n:ℝ)^α))) := by
      gcongr
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = 3*(((H n:ℝ)+3)*k*N*U)*weight n α := by unfold weight; ring
    _ ≤ 3*((B:ℝ)*S)*weight n α := by gcongr
    _ = _ := by ring

theorem start (hs : H n ≤ S) :
    (H n+3)*(2*(S/H n)+3) ≤ 20*S := by
  have hh := H_pos n
  calc
    _ ≤ (4*H n)*(2*(S/H n)+3) := Nat.mul_le_mul_right _ (by omega)
    _ = 8*(S/H n*H n)+12*H n := by ring
    _ ≤ _ := by have := Nat.div_mul_le_self S (H n); omega

end

end BSV2.RAM.Main.Job.Dense
