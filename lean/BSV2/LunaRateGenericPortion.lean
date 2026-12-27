import BSV2.AppendixScaleFactorySliceCap
import BSV2.AppendixScaleFactoryEnvelope

/-! A portion pays its setup once. The selected volume, its axis count and
the number of simultaneous batches remain separate parameters. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open RAM SparseCount

variable {b G F N U n k V d ell q X : ℕ} {α : ℝ}

theorem generic_portion_bound (h : Envelope b G F N U (2*n) X)
    (hα : 0 ≤ α) (hℓ : 1 ≤ ell) :
    (Slice.portion b G N U n k V d ell q α : ℝ) ≤
      2*(N:ℝ)*(X:ℝ)^37 + 53*(k:ℝ)*U*N +
        77*(k:ℝ)*U*V*((ell:ℝ)^q*((d:ℝ)+1)^α) := by
  have hsetup : ((setup b G N U (2*n)+116:ℕ):ℝ) ≤ (N:ℝ)*(X:ℝ)^37 := by
    exact_mod_cast h.setup_bound
  have hlow : (9:ℝ) ≤ (N:ℝ)*(X:ℝ)^37 := by
    have ht : 9 ≤ N*X^37 := calc
      9 ≤ X := by have := h.large; omega
      _ ≤ X^37 := Nat.le_self_pow (by decide) _
      _ ≤ N*X^37 := Nat.le_mul_of_pos_left _ h.size
    exact_mod_cast ht
  have hk : (k:ℝ) ≤ (k:ℝ)*U*N := by
    have ht := Nat.mul_le_mul_left k (Nat.mul_pos h.order h.size)
    have ht' : k ≤ k*U*N := by simpa [Nat.mul_assoc] using ht
    exact_mod_cast ht'
  have hm : (1:ℝ) ≤ (ell:ℝ)^q*((d:ℝ)+1)^α := by
    have h₁ : (1:ℝ) ≤ (ell:ℝ)^q := one_le_pow₀ (by exact_mod_cast hℓ)
    have h₂ : (1:ℝ) ≤ ((d:ℝ)+1)^α :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d+1 by omega)) hα
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hv : 76*(k:ℝ)*U*V ≤ 76*(k:ℝ)*U*V*((ell:ℝ)^q*((d:ℝ)+1)^α) :=
    le_mul_of_one_le_right (by positivity) hm
  have hd : (k:ℝ)*(denseCap U ell q α V d:ℝ) ≤
      (k:ℝ)*U*V*((ell:ℝ)^q*((d:ℝ)+1)^α) := by
    have ht := mul_le_mul_of_nonneg_left (denseCap_law U ell q α V d) (by positivity : (0:ℝ) ≤ k)
    convert ht using 1; ring
  unfold Slice.portion Slice.transitTime blankTime
  push_cast
  push_cast at hsetup
  nlinarith only [hsetup,hlow,hk,hv,hd]

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

