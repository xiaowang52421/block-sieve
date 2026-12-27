import BSV2.AppendixFourierPages
import BSV2.AppendixGenerate

/-! Space and word bounds for generated radix tables. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open BSV2.Appendix BSV2.Appendix.Gen
noncomputable section

def area (l v k : ℕ) := 4*(v*l^k*(k+1))+l^k

theorem area_le (l v k : ℕ) [NeZero l] :
    area l v k+1 ≤ l^k*((4*v+2)*(k+1)) := by
  have hp : 0 < l^k := pow_pos (NeZero.pos l) _
  unfold area
  calc
    _ ≤ 4*(v*l^k*(k+1))+2*l^k := by omega
    _ = l^k*(4*v*(k+1)+2) := by ring
    _ ≤ _ := by
      rw [show (4*v+2)*(k+1) = 4*v*(k+1)+2*(k+1) by ring]
      gcongr
      omega

theorem table_fit {K : Type} [CommRing K] [Fintype K] [DecidableEq K]
    {l j : ℕ} [NeZero l] {F : Phase K l} {T : Template K l}
    (hl : 2 ≤ l) (hj : 1 ≤ j) (h : Valid F j T) {i k : ℕ} (hi : i ≤ k) :
    4*(compile F T h.1 h.2.1 i).count+l^i ≤ area l (coefficient l T) k := by
  have ha : theta j ≤ (1:ℝ) := by
    unfold theta
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hh : (1:ℝ)/(2*(j:ℝ)) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hc : (compile F T h.1 h.2.1 i).count ≤ coefficient l T*l^i*(i+1) := by
    have hh : ((compile F T h.1 h.2.1 i).count:ℝ) ≤
        (coefficient l T:ℝ)*(l:ℝ)^i*((i:ℝ)+1) := by
      calc
        _ ≤ (gateCount l T.width T.rows T.code.calls T.code.size h.1 i:ℝ) := by
          exact_mod_cast compile_count F T h.1 h.2.1 i
        _ ≤ _ := by
          simpa only [coefficient, Nat.cast_mul, Nat.cast_ofNat, Real.rpow_one] using
            (gate_bound hl h.1 h.2.1 hj h.2.2.1 ha T.code.size i)
    exact_mod_cast hh
  unfold area
  calc
    _ ≤ 4*(coefficient l T*l^i*(i+1))+l^i := Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
    _ ≤ _ := by gcongr

theorem word_limit {l : ℕ} (hl : l=2 ∨ l=3) (k d : ℕ) :
    ((k+2)*l^k)^d ≤ 2^((k+1)*(3*d)) := by
  have h : (k+2)*l^k ≤ 2^((k+1)*3) := by
    have hp : k+2 ≤ (2:ℕ)^(k+1) := Nat.lt_two_pow_self
    have hq : l^k ≤ ((2:ℕ)^2)^k := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ 2^(k+1)*(2^2)^k := Nat.mul_le_mul hp hq
      _ = 2^((k+1)+2*k) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^((k+1)*3))^d := Nat.pow_le_pow_left h _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end
end BSV2.Appendix.Gen.Emit.Radix
