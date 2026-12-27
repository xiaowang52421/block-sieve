import BSV2.APRSharp
import BombieriVinogradov.Definitions.VaughanMeanValue

/-! The source Vaughan mean bounds the positive real parts of the
primitive nonprincipal Chebyshev sums. -/
namespace BSV2.Primes
open Finset Real
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
noncomputable section
open scoped Classical

theorem plusTwist_le_maximal (X q : ℕ) (χ : Char q) :
    plusTwist X χ ≤ maximalPsiNorm (X:ℝ) χ := by
  have hm : ‖psiCharacterSum X q χ‖ ≤ maximalPsiNorm (X:ℝ) χ := by
    unfold maximalPsiNorm
    exact le_sup' (fun y => ‖psiCharacterSum y q χ‖)
      (show X ∈ range (⌊(X:ℝ)⌋₊+1) by simp)
  have he : twisted X χ = (psiCharacterSum X q χ).re := by
    simp [twisted,psiCharacterSum,Complex.re_sum]
  exact max_le ((norm_nonneg _).trans hm) ((he.le.trans (Complex.re_le_norm _)).trans hm)

theorem bill_le_primitive (X q : ℕ) :
    bill X q ≤ ∑ χ ∈ primitiveCharacters q, maximalPsiNorm (X:ℝ) χ := by
  have hn (χ : Char q) : 0 ≤ maximalPsiNorm (X:ℝ) χ :=
    (le_max_left 0 _).trans (plusTwist_le_maximal X q χ)
  calc
    bill X q ≤ ∑ χ ∈ primary q, maximalPsiNorm (X:ℝ) χ := by
      unfold bill
      exact sum_le_sum fun χ _ => plusTwist_le_maximal X q χ
    _ ≤ ∑ χ ∈ primitiveCharacters q, maximalPsiNorm (X:ℝ) χ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro χ hχ
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2⟩
      · exact fun χ _ _ => hn χ

theorem bill_sum_le_mean (X W : ℕ) :
    (∑ q ∈ Icc 1 W, bill X q) ≤ primitivePsiMean (X:ℝ) W := by
  unfold primitivePsiMean
  apply sum_le_sum
  intro q hq
  have hp : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
  have hw : (1:ℝ) ≤ (q:ℝ)/(q.totient:ℝ) := (le_div_iff₀ hp).mpr (by
    simpa using (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q))
  have hn : 0 ≤ ∑ χ ∈ primitiveCharacters q, maximalPsiNorm (X:ℝ) χ := by
    exact sum_nonneg fun χ _ =>
      (le_max_left 0 _).trans (plusTwist_le_maximal X q χ)
  exact (bill_le_primitive X q).trans
    ((one_mul _).ge.trans (mul_le_mul_of_nonneg_right hw hn))

theorem basicMean_le (X W h : ℕ) (hx : X=2^h) (hx2 : 2≤X)
    (hw : 0<W) (hw6 : W^6≤X) :
    basicMeanValueMajorant (X:ℝ) W ≤ 24*(X:ℝ)*((h:ℝ)+1)^3 := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hwroot : (W:ℝ) ≤ (X:ℝ)^(1/6:ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (W:ℝ)^6)
      (show (W:ℝ)^6 ≤ X by exact_mod_cast hw6) (by norm_num : (0:ℝ)≤1/6)
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤W)] at hh
    norm_num at hh
    exact hh
  have hw2 : (W:ℝ)^2 ≤ (X:ℝ)^(1/2:ℝ) := by
    calc
      _ ≤ ((X:ℝ)^(1/6:ℝ))^2 := pow_le_pow_left₀ (by positivity) hwroot _
      _ = (X:ℝ)^(1/3:ℝ) := by rw [← Real.rpow_mul_natCast hx'.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h1 : (X:ℝ)^(5/6:ℝ)*(W:ℝ) ≤ X := by
    calc
      _ ≤ (X:ℝ)^(5/6:ℝ)*(X:ℝ)^(1/6:ℝ) :=
        mul_le_mul_of_nonneg_left hwroot (by positivity)
      _ = X := by rw [← Real.rpow_add hx']; norm_num
  have h2 : (X:ℝ)^(1/2:ℝ)*(W:ℝ)^2 ≤ X := by
    calc
      _ ≤ (X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = X := by rw [← Real.rpow_add hx']; norm_num
  have hwX : (W:ℝ) ≤ X := by
    exact_mod_cast ((Nat.le_self_pow (by decide : (6:ℕ)≠0) W).trans hw6)
  have hl : Real.log ((X:ℝ)*W) ≤ 2*((h:ℝ)+1) := by
    rw [Real.log_mul hx'.ne' hw'.ne']
    have hlog : Real.log (X:ℝ) ≤ (h:ℝ) := log_x hx
    have hlog' := Real.log_le_log hw' hwX
    linarith
  have hl0 : 0 ≤ Real.log ((X:ℝ)*W) := Real.log_nonneg (by
    have hW1 : (1:ℝ) ≤ W := by exact_mod_cast hw
    nlinarith)
  have hsum : (X:ℝ)+(X:ℝ)^(5/6:ℝ)*(W:ℝ)+(X:ℝ)^(1/2:ℝ)*(W:ℝ)^2 ≤ 3*X := by
    linarith
  unfold basicMeanValueMajorant
  calc
    _ ≤ (3*(X:ℝ)) * (2*((h:ℝ)+1))^3 :=
      mul_le_mul hsum (pow_le_pow_left₀ hl0 hl _) (by positivity) (by positivity)
    _ = _ := by ring

theorem mean_of_vaughan (h : VaughanMeanValueStatement) : MeanBound := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨⌈24*C⌉₊,?_⟩
  intro X W t hx hx2 hw hw6
  calc
    _ ≤ primitivePsiMean (X:ℝ) W := bill_sum_le_mean X W
    _ ≤ C * basicMeanValueMajorant (X:ℝ) W :=
      hh _ _ (by exact_mod_cast hx2) (by omega)
    _ ≤ C * (24*(X:ℝ)*((t:ℝ)+1)^3) :=
      mul_le_mul_of_nonneg_left (basicMean_le X W t hx hx2 hw hw6) hC.le
    _ ≤ (↑⌈24*C⌉₊:ℝ)*X*((t:ℝ)+1)^3 := by
      have hh' : 24*C ≤ (↑⌈24*C⌉₊:ℝ) := Nat.le_ceil _
      calc
        _ = (24*C)*(X:ℝ)*((t:ℝ)+1)^3 := by ring
        _ ≤ _ := by gcongr

end
end BSV2.Primes
