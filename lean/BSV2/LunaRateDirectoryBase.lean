import BSV2.DirectoryBasic
import BSV2.AppendixBankCode

/-! Bounds for a zero-based generator and its sparse directory. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM.Directory
noncomputable section

def virtLimit (v k d : ℕ) := ((v+k+2)*2^k)^d
def virtWidth (v k d : ℕ) := d*(v+2*k+2)+1

theorem virtLimit_bits (v k d : ℕ) : virtLimit v k d < 2^(virtWidth v k d) := by
  have h : (v+k+2)*2^k ≤ 2^(v+2*k+2) := by
    calc
      _ ≤ 2^(v+k+2)*2^k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add]; congr 1; omega
  unfold virtLimit virtWidth
  calc
    _ ≤ (2^(v+2*k+2))^d := Nat.pow_le_pow_left h _
    _ = 2^(d*(v+2*k+2)) := by rw [← pow_mul, Nat.mul_comm (v+2*k+2) d]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem directory_span_bound (v k : ℕ) : span v k+1 ≤ 2^k*(v+k+2)^6 := by
  let a := v+k+2
  let y := 2^k
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hy : 1 ≤ y := by dsimp [y]; exact Nat.one_le_two_pow
  have hv : v ≤ a := by dsimp [a]; omega
  have hk : k+1 ≤ a := by dsimp [a]; omega
  have hh : y ≤ a^2*y := Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < a) _)
  have h4 : 11 ≤ a^4 := (by decide : 11 ≤ (2:ℕ)^4) |>.trans (Nat.pow_le_pow_left ha _)
  calc
    _ = 4*(v*(2*y)*(k+1))+2*y+1 := rfl
    _ ≤ 4*(a*(2*y)*a)+2*y+1 := by gcongr
    _ ≤ 11*(a^2*y) := by nlinarith only [hh, hy]
    _ ≤ a^4*(a^2*y) := Nat.mul_le_mul_right _ h4
    _ = _ := by dsimp [a, y]; ring

theorem span_le_virtLimit (v k d : ℕ) (hd : 8 ≤ d) : span v k+1 ≤ virtLimit v k d := by
  have ha : 0 < v+k+2 := by omega
  have hy : 0 < (2:ℕ)^k := by positivity
  calc
    _ ≤ 2^k*(v+k+2)^6 := directory_span_bound ..
    _ ≤ (2^k)^6*(v+k+2)^6 :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = ((v+k+2)*2^k)^6 := by rw [mul_pow]; ring
    _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos ha hy) (by omega)

theorem directory_width_bound (v k d : ℕ) :
    virtWidth v k d + 2 ≤ (v+k+2)^(d+3) := by
  let a := v+k+2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hd : d ≤ a^d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _)
  have ha' : v+2*k+2 ≤ 2*a := by dsimp [a]; omega
  have hda : 2 ≤ a^d*a := by
    exact ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ha3 : 4*a ≤ a^3 := by
    calc
      _ = 2^2*a := by norm_num
      _ ≤ a^2*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
      _ = _ := by ring
  calc
    _ = d*(v+2*k+2)+3 := by unfold virtWidth; omega
    _ ≤ a^d*(2*a)+3 := Nat.add_le_add_right (Nat.mul_le_mul hd ha') _
    _ ≤ a^d*(4*a) := by
      rw [show a^d*(2*a) = 2*(a^d*a) by ring, show a^d*(4*a) = 4*(a^d*a) by ring]
      omega
    _ ≤ a^d*a^3 := Nat.mul_le_mul_left _ ha3
    _ = _ := by rw [← pow_add]

theorem directory_steps_mono (v k : ℕ) {d D : ℕ} (h : d ≤ D) :
    steps v k d ≤ steps v k D :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < v+k+2) h)

theorem directory_steps_le_virtLimit (v k d : ℕ) (hd : 1 ≤ d) :
    steps v k d ≤ virtLimit v k d := by
  unfold steps virtLimit
  rw [mul_pow, Nat.mul_comm ((v+k+2)^d)]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)


end
end BSV2.Appendix.Gen.Emit.Bank



