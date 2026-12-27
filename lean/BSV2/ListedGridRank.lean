import BSV2.ListedGridLimits

/-! The logarithmic hypothesis in the dense lemma gives the integral rank bound uniformly over all local tables. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Cost Filter
noncomputable section

def RankBound (K : ℝ) (s e L : ℕ) :=
  Real.log ((e:ℝ)+1) + Real.log ((L:ℝ)+1) ≤
    K * (ell s:ℝ) * Real.log ((ell s:ℝ)+1)

theorem rank_limit {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ s : ℕ in atTop, 2 ≤ ell s ∧
      ∀ e L, RankBound K s e L → e ≤ 2^(7*ell s^3) := by
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨B,hB⟩ := exists_nat_gt (K / Real.log 2)
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (B+2))] with s hs
  refine ⟨by omega,?_⟩
  intro e L h
  have hb : K ≤ (ell s:ℝ)*Real.log 2 :=
    ((div_le_iff₀ h2).mp hB.le).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show B≤ell s by omega)) h2.le)
  have hl : Real.log ((ell s:ℝ)+1) ≤ (ell s:ℝ) := by
    simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos
      (by positivity : 0 < (ell s:ℝ)+1)
  have H : (e:ℝ)+1 ≤ (2:ℝ)^(7*ell s^3) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    calc
      _ ≤ Real.log ((e:ℝ)+1) + Real.log ((L:ℝ)+1) :=
        le_add_of_nonneg_right (Real.log_nonneg (by simp))
      _ ≤ _ := h
      _ ≤ K * (ell s:ℝ) * (ell s:ℝ) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ ((ell s:ℝ)*Real.log 2) * (ell s:ℝ) * (ell s:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
      _ ≤ Real.log ((2:ℝ)^(7*ell s^3)) := by
        rw [Real.log_pow]
        push_cast
        nlinarith only [show 0 ≤ (ell s:ℝ)^3 * Real.log 2 by positivity]
  exact_mod_cast (le_trans (by simp : (e:ℝ) ≤ (e:ℝ)+1) H)

end

end BSV2.RAM.Gen.ListedGrid
