import BSV2.LunaRateVDenseHeaders
import BSV2.LunaRateDirectoryBase

/-! Budgets for all width pages, including the largest word read by the generator. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open Finset
noncomputable section

theorem dense_control_le {v k g : ℕ} (hk : k ≤ g) : v+k+2 ≤ (v+1)*(g+2) := by
  nlinarith only [hk, Nat.zero_le (v*g), Nat.zero_le v]

theorem dense_span_le (v k g V : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    span v k+1 ≤ V*(8*(v+1)*(g+2)) := by
  have h : 8*v*(k+1)+3 ≤ 8*(v+1)*(g+2) := by
    have h' := Nat.mul_le_mul_left (8*v) (show k+1 ≤ g+1 by omega)
    nlinarith only [h', Nat.zero_le v, Nat.zero_le g]
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  calc
    _ = 2^k*(8*v*(k+1)+2)+1 := by unfold span; ring
    _ ≤ 2^k*(8*v*(k+1)+3) := by nlinarith only [hp]
    _ ≤ _ := Nat.mul_le_mul hV h

theorem dense_space_le (v k g V : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    space v k ≤ 8*(v+1)*V*(g+2)^2 := by
  have hw : widths k+1 ≤ g+2 := by unfold widths; omega
  calc
    _ ≤ (g+2)*(V*(8*(v+1)*(g+2))) :=
      Nat.mul_le_mul hw (dense_span_le v k g V hk hV)
    _ = _ := by ring

theorem dense_size_le (v k g V : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    size v k ≤ 8*(v+1)*V*(g+2)^3 := by
  calc
    _ ≤ (g+2)*(8*(v+1)*V*(g+2)^2) :=
      Nat.mul_le_mul (by omega : k+1 ≤ g+2) (dense_space_le v k g V hk hV)
    _ = _ := by ring

theorem dense_steps_le (v k g V d : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    steps v k d ≤ V*((v+1)*(g+2))^d :=
  Nat.mul_le_mul hV (Nat.pow_le_pow_left (dense_control_le hk) d)

theorem dense_bank_le {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
    (k g V : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    U.bankWords k ≤ 8*(U.factor+1)*V*(g+2)^3 + V*((U.factor+1)*(g+2))^U.degree :=
  Nat.add_le_add (dense_size_le _ _ _ _ hk hV) (dense_steps_le _ _ _ _ _ hk hV)

theorem dense_ceiling_le (t v k g V d : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    ceiling t v k d ≤
      (((t+8*(v+1)*V*(g+2)^3+2)*((v+1)*(g+2))*V)^d) := by
  unfold ceiling
  have hs := dense_size_le v k g V hk hV
  have hc := dense_control_le (v:=v) hk
  gcongr

theorem dense_word_bits (t v k g V d : ℕ) (hk : k ≤ g) (hV : 2^k ≤ V) :
    Nat.log 2 (ceiling t v k d)+1 ≤
      Nat.log 2 (((t+8*(v+1)*V*(g+2)^3+2)*((v+1)*(g+2))*V)^d)+1 :=
  Nat.add_le_add_right (Nat.log_mono_right (dense_ceiling_le t v k g V d hk hV)) 1

theorem dense_steps_sum (v g V d : ℕ) (hV : 0 < V) :
    (∑ k ∈ range (denseK g V+1), steps v k d) ≤
      2*V*((v+1)*(g+2))^d := by
  calc
    _ = ∑ k ∈ range (denseK g V+1), 2^k*(v+k+2)^d := rfl
    _ ≤ ∑ k ∈ range (denseK g V+1), 2^k*((v+1)*(g+2))^d := by
      apply sum_le_sum
      intro k hk
      have hkg : k ≤ g := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_left ..)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dense_control_le hkg) _)
    _ = (∑ k ∈ range (denseK g V+1), 2^k)*((v+1)*(g+2))^d := by rw [sum_mul]
    _ ≤ 2*V*((v+1)*(g+2))^d := by
      apply Nat.mul_le_mul_right
      have hh := denseK_pow g V hV
      calc
        _ ≤ 2^(denseK g V+1) := geom_two_le _
        _ ≤ 2*V := by rw [pow_succ]; omega

theorem dense_steps_overhead (v g V d : ℕ) (hV : 0 < V) :
    5+(∑ k ∈ range (denseK g V+1), (steps v k d+41)) ≤
      5+84*V*((v+1)*(g+2))^d := by
  have ht : (∑ k ∈ range (denseK g V+1), (steps v k d+41)) ≤
      42*(∑ k ∈ range (denseK g V+1), steps v k d) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hp : 1 ≤ steps v k d := by
      unfold steps
      exact Nat.mul_pos (by positivity) (by positivity)
    omega
  calc
    _ ≤ 5+42*(∑ k ∈ range (denseK g V+1), steps v k d) := Nat.add_le_add_left ht _
    _ ≤ _ := by
      have := Nat.mul_le_mul_left 42 (dense_steps_sum v g V d hV)
      nlinarith only [this]

end
end BSV2.Appendix.Gen.Emit.Bank
