import BSV2.ShearDriver

/-! The physical dispatcher and the source circuit share a time allowance. Only the width and the certified gate count enter this estimate. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} {t v K k a B L d n S : ℕ} {m s w : Mem}

namespace UniformShear
variable (U : UniformShear b α)

theorem paid (t K : ℕ) (ha : 0 ≤ α) : Paid (U.plan t K) (fastConstant b U.factor) α := by
  refine ⟨fun k => ⟨_,(U.good k).run,?_⟩,fun k => ?_⟩
  · rw [DAG.size_toNet]
    let N := (U.table k).count
    have hu := Nat.le_mul_of_pos_right N (by unfold perGate;omega : 0 < perGate b)
    change N ≤ 58+(178+(35+N*perGate b+2^k*14))+156+2^k*38+52
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    omega
  · have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1) ha
    have hz := one_le_mul_of_one_le_of_one_le hp hr
    have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2:ℝ)^k)
    have hc := runtime_bound b k (U.table k).count U.factor ha (U.count k)
    simp only [Plan.unitTime,Plan.sendTime,plan,fastConstant]
    push_cast
    linarith only [hc,hz,he]

theorem paid_at (t K : ℕ) {β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) :
    Paid (U.plan t K) (fastConstant b U.factor) β := by
  have h := U.paid t K ha
  refine ⟨h.proof,fun k => (h.bound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) hab) (by positivity)

end UniformShear

end BSV2.Appendix.Gen.Emit.Bank
