import BSV2.LunaRateDirectoryBase
import BSV2.ShearSource

/-! Bounds on the ordinary directory and its uniform generation budget. -/
namespace BSV2.Appendix.Gen.Emit.Bank
noncomputable section

theorem ordinary_fit {α : ℝ} {v k N : ℕ} (hu : α ≤ 1)
    (hc : (N : ℝ) ≤ v*(2 : ℝ)^k*((k : ℝ)+1)^α) : 4*N+2^k ≤ span v k := by
  have hr : ((k : ℝ)+1)^α ≤ (k : ℝ)+1 := by
    calc
      _ ≤ ((k : ℝ)+1)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.le_add_left 1 k)) hu
      _ = _ := Real.rpow_one _
  have hnR : (N : ℝ) ≤ (v : ℝ)*2^k*((k : ℝ)+1) :=
    hc.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hn : N ≤ v*2^k*(k+1) := by exact_mod_cast hnR
  calc
    4*N+2^k ≤ 4*(v*2^k*(k+1))+2^k := by gcongr
    _ ≤ _ := by
      unfold span
      gcongr <;> omega

theorem ordinary_budget (a : ℕ) : ∃ d : ℕ, 8 ≤ d ∧ ∀ v k : ℕ,
    2^((k+1)*a) ≤ virtLimit v k d ∧ 4 ≤ virtLimit v k d ∧
    2^k*(k+2)^a+512*(span v k+1) ≤ steps v k d := by
  refine ⟨a+16, by omega, ?_⟩
  intro v k
  have hq : 2 ≤ v+k+2 := by omega
  have hb : 2 ≤ (v+k+2)*2^k :=
    hq.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hp : 2^(k+1) ≤ (v+k+2)*2^k := by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (2^k) hq
  have hc : (k+2)^a+512*(v+k+2)^6 ≤ (v+k+2)^(a+16) := by
    let q := v+k+2
    have h1 : (k+2)^a ≤ q^(a+15) :=
      (Nat.pow_le_pow_left (show k+2 ≤ q by dsimp [q]; omega) a).trans
        (Nat.pow_le_pow_right (by dsimp [q]; omega) (by omega))
    have h2 : 512*q^6 ≤ q^(a+15) := by
      calc
        _ = 2^9*q^6 := by norm_num
        _ ≤ q^9*q^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
        _ = q^15 := by rw [← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by dsimp [q]; omega) (by omega)
    change (k+2)^a+512*q^6 ≤ q^(a+16)
    calc
      _ ≤ q^(a+15)+q^(a+15) := Nat.add_le_add h1 h2
      _ = 2*q^(a+15) := by ring
      _ ≤ q*q^(a+15) := Nat.mul_le_mul_right _ hq
      _ = _ := by rw [show a+16 = (a+15)+1 by omega, pow_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold virtLimit
    calc
      _ = (2^(k+1))^a := by rw [pow_mul]
      _ ≤ ((v+k+2)*2^k)^a := Nat.pow_le_pow_left hp _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  · unfold virtLimit
    calc
      _ = (2 : ℕ)^2 := by decide
      _ ≤ ((v+k+2)*2^k)^2 := Nat.pow_le_pow_left hb _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  · calc
      _ ≤ 2^k*(k+2)^a+512*(2^k*(v+k+2)^6) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (directory_span_bound v k)) _
      _ = 2^k*((k+2)^a+512*(v+k+2)^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc

end
end BSV2.Appendix.Gen.Emit.Bank
