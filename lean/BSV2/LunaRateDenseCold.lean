import BSV2.LunaRateDense

/-! A fixed cold exponent is affordable once it is at most the input logarithm. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b h k D : ℕ} [Fact p.Prime]
variable {z : WideJob p d b}
noncomputable section

theorem cold_pos_of_exponent (z : WideJob p d b) (hk : k ≤ ell z.val.n) :
    1 ≤ z.val.cold k := by
  have he : ell z.val.n*k ≤ (ell z.val.n)^8 :=
    (Nat.mul_le_mul_left _ hk).trans (by
      simpa only [pow_two] using (Nat.pow_le_pow_right (ell_pos z.val.n) (by decide : 2 ≤ 8)))
  have hp : H z.val.n^k ≤ Supply.padding z.val.n := by
    unfold Supply.padding
    calc
      _ ≤ (2^ell z.val.n)^k := Nat.pow_le_pow_left (height_lt _).le _
      _ = 2^(ell z.val.n*k) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have hs : Supply.padding z.val.n ≤ z.val.S :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 18*(z.val.L+1)^2)).trans z.val.ok.room
  change 1 ≤ z.val.S / (H z.val.n)^k
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos _))).mpr
  simpa only [one_mul] using hp.trans hs

theorem fullCost_rate_cold (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) (hh : h ≤ H z.val.n)
    (hd : h^2 ≤ H z.val.n ∨ (divisor D (ell z.val.n) ≤ h ∧
      axes z ≤ 2^root (axes z) (ell z.val.n) (b0 h D (ell z.val.n))))
    (hk : k ≤ ell z.val.n) :
    (fullCost F k z : ℝ) ≤ 4*(z.val.cold k : ℝ) +
      ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
          (H z.val.n : ℝ) := by
  have hc : (1:ℝ) ≤ z.val.cold k := by exact_mod_cast cold_pos_of_exponent z hk
  have ht := fullCost_rate (k:=k) F he ha hh hd
  linarith only [hc,ht]

end
end BSV2.RAM.Main.Job.WideJob

