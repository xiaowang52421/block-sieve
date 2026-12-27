import BSV2.LambdaSubpower
import BSV2.GenPlanFrame

/-! Uniformly over the entire resolution interval, the cost of N times any fixed polynomial in H,e,L is little-o of S. This also bounds the actual packed array length. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

open Asymptotics

theorem local_absorb (p k C : ℕ) [Fact p.Prime] :
    ∀ᶠ n in atTop, C*localSize p n^k ≤ padding n := by
  filter_upwards [H_to_top.eventually (eventually_ge_atTop C),parameter_eventually,
    limit_absorb (1+9*k)] with n hc hn hu
  rw [pow_add,pow_one,pow_mul] at hu
  exact (Nat.mul_le_mul (hc.trans (limit_height n))
    (Nat.pow_le_pow_left (local_limit p hn) _)).trans hu

noncomputable def per_period (p k n S : ℕ) [Fact p.Prime] :=
  Seed.period n p (parameter n) S * localSize p n^k

theorem period_absorb (p k C : ℕ) [Fact p.Prime] :
    ∀ᶠ n in atTop, ∀ S, Resolution n S → C*per_period p k n S ≤ S := by
  filter_upwards [local_absorb p k C,Seed.ready p,parameter_eventually] with n hc hr hn
  intro S hs
  have ht := (hr _ _ hn hs).length.2.2.1
  have he := (Seed.rank_bounds (p:=p) hn.1).1
  rw [per_period,mul_left_comm,mul_comm]
  exact (Nat.mul_le_mul_right _ (hc.trans (Nat.le_mul_of_pos_right _ he))).trans ht

theorem period_little (p k : ℕ) [Fact p.Prime] {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, Resolution n (s n)) :
    (fun n => (per_period p k n (s n):ℝ)) =o[atTop] (fun n => (s n:ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨C,hC⟩ := exists_nat_gt c⁻¹
  filter_upwards [hs,period_absorb p k C] with n hn hu
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hc).mp
  apply (mul_le_mul_of_nonneg_right hC.le (by positivity : 0 ≤ (per_period p k n (s n):ℝ))).trans
  exact_mod_cast hu _ hn

theorem weight_fit (p d : ℕ) [Fact p.Prime] :
    ∀ᶠ n in atTop, ∀ S, Resolution n S →
      weightSize p d n (parameter n) S < S := by
  filter_upwards [period_absorb p 15 1,Seed.ready p,parameter_eventually] with n hu hr hn
  intro S hs
  have h := hu S hs
  rw [one_mul] at h
  exact (size ⟨n,S,hr _ _ hn hs⟩ d).trans h

end BSV2.RAM.Gen.LambdaTable
