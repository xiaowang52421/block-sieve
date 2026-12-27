import BSV2.LambdaCost
import BSV2.LambdaSearch

/-! The per-address polynomial in the three actual parameters is smaller than every positive power of the input-table length. The exponent is fixed independently of the resolution. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

open Asymptotics

theorem subpower_of_padding {f : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ padding n)
    {ε : ℝ} (he : 0 < ε) :
    (fun n => (f n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)^ε) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 1 < (d:ℝ)*ε := (div_lt_iff₀ he).mp hd
  have hp : 0 < d := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hd)
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨C,hC⟩ := exists_nat_gt c⁻¹
  filter_upwards [h, scratch_small (2*d),
    ell_to_top.eventually (eventually_ge_atTop C),eventually_ge_atTop (1:ℕ)] with n hn hs hC' h1
  have hcn : c⁻¹ ≤ (padding n:ℝ) :=
    hC.le.trans (by exact_mod_cast (hC'.trans (Case.ell_le n)))
  have ht : (f n:ℝ) ≤ (padding n:ℝ) := by exact_mod_cast hn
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

variable [Fact p.Prime]

theorem local_limit (p : ℕ) [Fact p.Prime] (hn : Smooth n (parameter n)) :
    localSize p n ≤ limit n ^ 9 := by
  have h₁ := hn.2.2
  have hp : parameter n+1 ≤ limit n := h₁
  have h₂ : 2 ≤ limit n := by have := hn.1; omega
  have hc : 18 ≤ limit n ^ 5 :=
    (by decide : 18 ≤ 2^5).trans (Nat.pow_le_pow_left h₂ 5)
  have hr := (Seed.rank_bounds (p:=p) hn.1).2.trans
    (Nat.mul_le_mul hc (Nat.pow_le_pow_left hp 2))
  calc
    _ ≤ limit n * (limit n ^ 5 * limit n ^ 2) * limit n :=
      Nat.mul_le_mul (Nat.mul_le_mul (limit_height n) hr) ((Nat.le_succ _).trans hp)
    _ = _ := by ring

theorem local_subpower (p k : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 < ε) :
    (fun n => ((localSize p n ^ k:ℕ):ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)^ε) := by
  apply subpower_of_padding _ he
  filter_upwards [parameter_eventually,limit_absorb (9*k)] with n hn ht
  rw [pow_mul] at ht
  exact (Nat.pow_le_pow_left (local_limit p hn) k).trans ht

end BSV2.RAM.Gen.LambdaTable
