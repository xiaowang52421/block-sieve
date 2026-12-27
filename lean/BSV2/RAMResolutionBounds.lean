import BSV2.RAMTransfer
import BSV2.LunaRateTransfer

/-! A time comparison uniform in an external resolution. At the endpoint this uses the unshifted program constructed from the supplied shear. For positive slack it uses the stronger single adaptive program. The comparison parameter need not be evaluated by either program. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

variable {α : ℝ}

/-- Uniform constants are chosen before S. The program does not use S as advice. -/
theorem resolution_bounds (hb : 2 ≤ b) (hu : UniformKernels b α)
    (hl : 1/2 ≤ α) :
    ∃ (c k C : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      ((fun n => (T n:ℝ)) =O[atTop]
        (fun n => Cost.target ((α-1/2)/2) n*(ell n:ℝ)^k)) ∧
      ∀ᶠ n in atTop, ∀ S : ℕ, 0 < S → S ≤ n.sqrt →
        (T n:ℝ) ≤ (C:ℝ)*((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/(S:ℝ))*(ell n:ℝ)^k := by
  rcases hl.eq_or_lt with e|h
  · subst α
    obtain ⟨c,k,C,T,q,hq,hC⟩ := unshifted_program hb hu
    refine ⟨c,k,C,T,q,hq,IsBigO.of_bound (C:ℝ) ?_,?_⟩
    · filter_upwards [hC] with n hn
      simp only [Cost.target,sub_self,zero_div,Real.rpow_zero,mul_one]
      rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
      exact hn.trans_eq (mul_assoc ..)
    · filter_upwards [hC] with n hn
      intro S hs _
      have h := resolution_amgm n S hs 0
      simp only [sub_self,zero_div,Real.rpow_zero,mul_one] at h ⊢
      exact hn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
  obtain ⟨c,T,q,hq,_,ht⟩ := nonendpoint_bound hb
  obtain ⟨hc,_,hr⟩ := ht α h
  exact ⟨c,0,1,T,q,hq,by simpa only [pow_zero,mul_one] using hc,by
    simpa only [Nat.cast_one,one_mul,pow_zero,mul_one] using hr⟩

theorem balanced_bound (hb : 2 ≤ b) (hu : UniformKernels b α) (hl : 1/2 ≤ α) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop]
        (fun n => Cost.target ((α-1/2)/2) n*(ell n:ℝ)^k) := by
  obtain ⟨c,k,_,T,q,hq,ht,_⟩ := resolution_bounds hb hu hl
  exact ⟨c,k,T,q,hq,ht⟩

end BSV2.RAM.Main
