import BSV2.GenWeightExec

/-! The uniform startup cost is smaller than every fixed positive power of the side length. This includes the search for the smooth parameter. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

open Asymptotics

def setupTime (n : ℕ) := 2000*(H n+1)^2+searchCost (limit n)

theorem setup_time_le (n : ℕ) : setupTime n ≤ limit n^16 := by
  have h : 2 ≤ limit n := Nat.le_self_pow (Nat.pow_pos (ell_pos n)).ne' _
  have h₁ := limit_height n
  have h₂ : limit n ≤ limit n^2 := by nlinarith
  have h₃ : limit n^2 ≤ limit n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have ha : (H n+1)^2 ≤ (2*limit n)^2 := Nat.pow_le_pow_left (by omega) 2
  have hb : searchCost (limit n) ≤ 65*limit n^3 := by
    unfold searchCost
    nlinarith
  have hc : 8065 ≤ limit n^13 :=
    (by decide : 8065 ≤ 2^13).trans (Nat.pow_le_pow_left h _)
  unfold setupTime
  apply le_trans (b:=8065*limit n^3)
  · nlinarith only [h₃,ha,hb]
  · exact (Nat.mul_le_mul_right _ hc).trans_eq (by rw [← pow_add])

theorem setup_subpower {ε : ℝ} (he : 0 < ε) :
    (fun n => (setupTime n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)^ε) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 1 < (d:ℝ)*ε := (div_lt_iff₀ he).mp hd
  have hp : 0 < d := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hd)
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨C,hC⟩ := exists_nat_gt c⁻¹
  filter_upwards [limit_absorb 16, scratch_small (2*d),
    ell_to_top.eventually (eventually_ge_atTop C), eventually_ge_atTop (1:ℕ)] with n hn hs hC' h1
  have hcn : c⁻¹ ≤ (padding n:ℝ) :=
    hC.le.trans (by exact_mod_cast (hC'.trans (Case.ell_le n)))
  have ht : (setupTime n:ℝ) ≤ (padding n:ℝ) := by exact_mod_cast (setup_time_le n).trans hn
  have hm : 1 ≤ (n.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr h1
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hc).mp
  apply (mul_le_mul hcn ht (by positivity) (by positivity)).trans
  rw [← sq]
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (n.sqrt:ℝ))]
  exact le_trans (b:=(n.sqrt:ℝ)) (by exact_mod_cast hs) (by
    rw [mul_comm ε]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm hd'.le)

end BSV2.RAM.Gen.LambdaTable
