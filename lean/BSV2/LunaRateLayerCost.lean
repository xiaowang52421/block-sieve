import BSV2.LunaRateLayer
import BSV2.LunaRateSum
import BSV2.RAMTourPair

/-! Both physical branches fit the common layer unit. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1 < p^(d+1))]
noncomputable section

omit [Fact (1 < p^(d+1))] in
private theorem cold_le_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    (z.val.cold 4 : ℝ)+1 ≤ layerUnit F z j := by
  have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
  calc
    _ = 1*((z.val.cold 4:ℝ)+1) := by ring
    _ ≤ (H z.val.n:ℝ)*((z.val.cold 4:ℝ)+1) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((z.val.cold 4:ℝ)+1)*(H z.val.n:ℝ) := by ring
    _ ≤ _ := layerUnit_cold F z j he ha

theorem tourFee_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request)
    (j : ℕ) (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hs : H z.val.n < (heightJ z j)^2)
    (hr : 2^root (axes z) (ell z.val.n) (betaJ z j) ≤ axes z) :
    (tourFee F 4 z v (betaJ z j) : ℝ) ≤
      4*((ell z.val.n:ℝ)+1)*layerUnit F z j := by
  have hb : divisor (2*clockAt z) (ell z.val.n) ≤ heightJ z j :=
    divisor_clock_le z he hs
  have ht := passes_total_rate (z:=z) (v:=v) (k:=4) (D:=2*clockAt z)
    F he ha (heightJ_le z j) hs hb hr
  change (tourFee F 4 z v (betaJ z j) : ℝ) ≤
    ((ell z.val.n:ℝ)+1)*((z.val.cold 4:ℝ)+1) +
      (ell z.val.n:ℝ)*(2*(H z.val.n:ℝ)*((z.val.cold 4:ℝ)+1) + layerUnit F z j) at ht
  have hc := layerUnit_cold F z j he ha
  have hc' := cold_le_layerUnit F z j he ha
  have hu : 0 ≤ layerUnit F z j := (by norm_num : (0:ℝ) ≤ 1).trans (layerUnit_one F z j he ha)
  have htwo : 2*(H z.val.n:ℝ)*((z.val.cold 4:ℝ)+1) ≤ 2*layerUnit F z j := by
    calc
      _ = 2*(((z.val.cold 4:ℝ)+1)*(H z.val.n:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)
  calc
    _ ≤ _ := ht
    _ ≤ ((ell z.val.n:ℝ)+1)*layerUnit F z j +
        (ell z.val.n:ℝ)*(3*layerUnit F z j) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hc' (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith only [htwo]) (by positivity))
    _ = (4*(ell z.val.n:ℝ)+1)*layerUnit F z j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu

theorem bothFee_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request)
    (j : ℕ) (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hs : sparseJ z j) :
    (bothFee F 4 z v (betaJ z j) : ℝ) ≤
      8*((ell z.val.n:ℝ)+1)*layerUnit F z j := by
  have h₀ := tourFee_layerUnit F z {v with neg:=false} j he ha hs.1 hs.2.2
  have h₁ := tourFee_layerUnit F z {v with neg:=true} j he ha hs.1 hs.2.2
  unfold bothFee
  push_cast
  linarith only [h₀,h₁]

omit [Fact (1 < p^(d+1))] in
theorem fullCost_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b)
    (j : ℕ) (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hs : ¬ sparseJ z j) :
    (fullCost F 4 z : ℝ) ≤ 8*layerUnit F z j := by
  have hd : (heightJ z j)^2 ≤ H z.val.n ∨
      (divisor (2*clockAt z) (ell z.val.n) ≤ heightJ z j ∧
        axes z ≤ 2^root (axes z) (ell z.val.n) (betaJ z j)) := by
    by_cases hh : H z.val.n < (heightJ z j)^2
    · right
      have hb := divisor_clock_le z he hh
      have hp : 0 < betaJ z j := b0_pos (ell_pos _) hb
      have hr : ¬ 2^root (axes z) (ell z.val.n) (betaJ z j) ≤ axes z :=
        fun hr => hs ⟨hh,hp,hr⟩
      exact ⟨hb,(Nat.lt_of_not_ge hr).le⟩
    · left
      omega
  have ht := fullCost_rate (z:=z) (k:=4) (D:=2*clockAt z)
    F he ha (heightJ_le z j) hd
  change (fullCost F 4 z : ℝ) ≤ 2*((z.val.cold 4:ℝ)+1) + layerUnit F z j at ht
  have hc := cold_le_layerUnit F z j he ha
  have hu : 0 ≤ layerUnit F z j := (by norm_num : (0:ℝ) ≤ 1).trans (layerUnit_one F z j he ha)
  linarith only [ht,hc,hu]

end
end BSV2.RAM.Main.Job.WideJob



