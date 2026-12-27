import BSV2.ShearSource
import BSV2.AppendixAddresses

/-! Bounds for using one fixed command at every width. -/
namespace BSV2.Appendix.Gen.Emit.Bank

private theorem list_base_le (v k : ℕ) : v+k+2 ≤ 2^((k+1)*(v+2)) := by
  have h : v+k+2 ≤ (k+1)*(v+2) := by nlinarith
  exact (show v+k+2 < 2^(v+k+2) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) h)

private theorem list_peak_le (v k d : ℕ) :
    ((1+2)*(v+k+2)*2^k)^d ≤ 2^((k+1)*((v+5)*d)) := by
  have h : (1+2)*(v+k+2)*2^k ≤ 2^((k+1)*(v+5)) := calc
    _ ≤ 2^2 * 2^((k+1)*(v+2)) * 2^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (list_base_le v k))
    _ = 2^(2+(k+1)*(v+2)+k) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    _ ≤ (2^((k+1)*(v+5)))^d := Nat.pow_le_pow_left h d
    _ = _ := by rw [← pow_mul,mul_assoc]

private theorem list_space_le (v k : ℕ) :
    space v k ≤ 2^((k+1)*(1+(v+2)*7)) := by
  calc
    _ ≤ 2^k*(v+k+2)^7 := space_le v k
    _ ≤ 2^k*(2^((k+1)*(v+2)))^7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (list_base_le v k) _)
    _ = 2^(k+((k+1)*(v+2))*7) := by rw [← pow_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem list_time_base (v k : ℕ) : v+k+2 ≤ (k+2)^(v+3) := by
  calc
    _ ≤ (v+2)*(k+2) := by nlinarith
    _ ≤ 2^(v+2)*(k+2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ (k+2)^(v+2)*(k+2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [show v+3=(v+2)+1 by omega]; exact (pow_succ _ _).symm

private theorem list_time_le (v k d : ℕ) :
    steps v k d+100 ≤ 2^k*(k+2)^((v+3)*d+7) := by
  have h : steps v k d ≤ 2^k*(k+2)^((v+3)*d) := by
    unfold steps
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (list_time_base v k) d)
  have h' : 128 ≤ (k+2)^7 := by
    change 2^7 ≤ (k+2)^7
    exact Nat.pow_le_pow_left (by omega) _
  have hp : 0 < 2^k*(k+2)^((v+3)*d) := by positivity
  calc
    _ ≤ 2^k*(k+2)^((v+3)*d)+100 := Nat.add_le_add_right h _
    _ ≤ (2^k*(k+2)^((v+3)*d))*128 := by omega
    _ ≤ (2^k*(k+2)^((v+3)*d))*((k+2)^7) := Nat.mul_le_mul_left _ h'
    _ = _ := by rw [pow_add]; ac_rfl

def listExponent (v d : ℕ) := (v+10)*(d+10)+100

theorem listCommand_bounds (v d k : ℕ) :
    space v k ≤ 2^((k+1)*listExponent v d) ∧
    (( (1+2)*(v+k+2)*2^k)^d) ≤ 2^((k+1)*listExponent v d) ∧
    steps v k d+100 ≤ 2^k*(k+2)^(listExponent v d) := by
  have hs : 1+(v+2)*7 ≤ listExponent v d := by unfold listExponent; nlinarith
  have hp : (v+5)*d ≤ listExponent v d := by unfold listExponent; nlinarith
  have ht : (v+3)*d+7 ≤ listExponent v d := by unfold listExponent; nlinarith
  refine ⟨(list_space_le v k).trans (Nat.pow_le_pow_right (by decide) ?_),
    (list_peak_le v k d).trans (Nat.pow_le_pow_right (by decide) ?_),
    (list_time_le v k d).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < k+2) ht))⟩
  · exact Nat.mul_le_mul_left _ hs
  · exact Nat.mul_le_mul_left _ hp

end BSV2.Appendix.Gen.Emit.Bank

