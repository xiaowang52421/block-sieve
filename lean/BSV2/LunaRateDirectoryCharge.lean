import BSV2.LunaRateDirectoryBase

namespace BSV2.Appendix.Gen.Emit.Bank
open RAM.Directory
noncomputable section

theorem directory_charge_bound (v k d : ℕ) (hd : 8 ≤ d) :
    256+(steps v k d+2*(span v k+1)+3)*RAM.Directory.fee (virtWidth v k d) ≤ steps v k (3*d+19) := by
  let a := v+k+2
  let y := 2^k
  let T := steps v k d
  let Y := y*a^(3*d+6)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hy : 1 ≤ y := by dsimp [y]; exact Nat.one_le_two_pow
  have hT : 1 ≤ T := by dsimp [T, steps]; exact Nat.mul_pos (by positivity) (by positivity)
  have hl : span v k+1 ≤ T :=
    (directory_span_bound ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < v+k+2) (by omega)))
  have hf : RAM.Directory.fee (virtWidth v k d) ≤ 1000*(a^(d+3))^2 := by
    unfold RAM.Directory.fee
    gcongr
    have hw := directory_width_bound v k d
    dsimp [a]
    omega
  have he : T*(a^(d+3))^2 = Y := by
    dsimp [T, Y, y, a]
    unfold steps
    rw [← pow_mul, Nat.mul_assoc, ← pow_add]
    congr 1
    congr 1
    omega
  have hY : 1 ≤ Y := by dsimp [Y, y, a]; exact Nat.mul_pos (by positivity) (by positivity)
  calc
    _ ≤ 256+(6*T)*(1000*(a^(d+3))^2) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul (by change T+2*(span v k+1)+3 ≤ 6*T; omega) hf) _
    _ = 256+6000*Y := by rw [← he]; ring
    _ ≤ 8192*Y := by omega
    _ ≤ Y*a^13 := by
      rw [Nat.mul_comm 8192 Y]
      exact Nat.mul_le_mul_left _ ((by decide : 8192 ≤ (2:ℕ)^13).trans (Nat.pow_le_pow_left ha _))
    _ = _ := by
      dsimp [Y, y, a]
      unfold steps
      rw [show 3*d+19 = (3*d+6)+13 by omega, pow_add]
      ring

theorem directory_block_bound (v k d t : ℕ) :
    block (virtWidth v k d) (t+(span v k+1)) (steps v k d+1) ≤
      t+(256+(steps v k d+2*(span v k+1)+3)*RAM.Directory.fee (virtWidth v k d)) := by
  have hf : virtWidth v k d+2 ≤ RAM.Directory.fee (virtWidth v k d) := by
    unfold RAM.Directory.fee
    nlinarith
  have hp : 0 < RAM.Directory.fee (virtWidth v k d) := by omega
  have hm : (steps v k d+1)*(virtWidth v k d+2)+(span v k+1) ≤
      (steps v k d+2*(span v k+1)+3)*RAM.Directory.fee (virtWidth v k d) := by
    calc
      _ ≤ (steps v k d+1)*RAM.Directory.fee (virtWidth v k d) +
          (span v k+1)*RAM.Directory.fee (virtWidth v k d) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.le_mul_of_pos_right _ hp)
      _ = (steps v k d+1+(span v k+1))*RAM.Directory.fee (virtWidth v k d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold block
  omega


end
end BSV2.Appendix.Gen.Emit.Bank



