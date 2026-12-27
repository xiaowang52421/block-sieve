import BSV2.BundleReturn

/-! Transposing the root packets. The word of root k is stored in its
complementary slot x k, and readBack extracts the coefficient at each
front divisor. -/
namespace BSV2.Bundle
open Finset
noncomputable section

variable {n v b : ℕ}

theorem backNode_expand (x : ℕ → ℕ) (k t : ℕ) :
    Node.back b n v (x k) (backNode n v k) t =
      ∑ d ∈ (front n v).divisors,
        if root n v k*d=t then readBack b n (front n v) d (x k) else 0 := by
  simp only [Node.back, backNode, pow_zero, Nat.div_one, returns, front]

theorem input_select (F : ℕ → ZMod b) (hf : SmallInput n F)
    {a : ℕ} (ha : 0 < a) (y : ZMod b) :
    (∑ t ∈ initial n.sqrt, F t * (if a=t then y else 0)) = F a * y := by
  classical
  by_cases h : a ≤ n.sqrt
  · have hm : a ∈ initial n.sqrt := mem_initial.mpr ⟨ha,h⟩
    simp [mul_ite, mul_zero, sum_ite_eq, hm]
  · have hm : a ∉ initial n.sqrt := by
      intro hh
      exact h (mem_initial.mp hh).2
    have hz := hf a (by omega)
    simp [mul_ite, mul_zero, sum_ite_eq, hm, hz]

theorem packet_split (hv : 0 < v) (x : ℕ → ℕ) (F : ℕ → ZMod b)
    (hf : SmallInput n F) :
    (∑ t ∈ initial n.sqrt, F t *
      (∑ k ∈ range (rootCount n v), Node.back b n v (x k) (backNode n v k) t)) =
      ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors,
        F (root n v k*d) * readBack b n (front n v) d (x k) := by
  classical
  calc
    _ = ∑ t ∈ initial n.sqrt, ∑ k ∈ range (rootCount n v),
          ∑ d ∈ (front n v).divisors,
            F t * (if root n v k*d=t then readBack b n (front n v) d (x k) else 0) := by
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [backNode_expand, mul_sum]
    _ = ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors,
          ∑ t ∈ initial n.sqrt,
            F t * (if root n v k*d=t then readBack b n (front n v) d (x k) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun k hk => sum_congr rfl fun d hd => ?_
      apply input_select F hf
      exact Nat.mul_pos (Nat.pos_of_mem_divisors (root_mem hv (mem_range.mp hk)))
        (Nat.pos_of_mem_divisors hd)

theorem packet_mixed (hv : 0 < v) (x : ℕ → ℕ) (F : ℕ → ZMod b)
    (hf : SmallInput n F) (Y : ℕ → ℕ → ZMod b)
    (hy : ∀ k < rootCount n v, ∀ d ∈ (front n v).divisors,
      readBack b n (front n v) d (x k) = Y k d) :
    (∑ t ∈ initial n.sqrt, F t *
      (∑ k ∈ range (rootCount n v), Node.back b n v (x k) (backNode n v k) t)) =
      ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors,
        F (root n v k*d) * Y k d := by
  rw [packet_split hv x F hf]
  refine sum_congr rfl fun k hk => sum_congr rfl fun d hd => ?_
  rw [hy k (mem_range.mp hk) d hd]

end
end BSV2.Bundle
