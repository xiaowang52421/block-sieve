import BSV2.LunaRateReachPlans
import BSV2.LunaRateLayer
import BSV2.LunaReachGen

/-! Charge every proposal in the normal enumeration of an actual clock
program to the common layer unit. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM SparseCount Filter
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

@[instance_reducible] private def blockFintype {t g N : ℕ} (A : Axis.Partition t g)
    (Q : Axis.Moduli (Fin t) N) (i : Fin g) : Fintype (A.Block Q i) := by
  unfold Axis.Partition.Block
  infer_instance

private def blockDecidableEq {t g N : ℕ} (A : Axis.Partition t g)
    (Q : Axis.Moduli (Fin t) N) (i : Fin g) : DecidableEq (A.Block Q i) := by
  unfold Axis.Partition.Block
  infer_instance

@[instance_reducible] private def liveFintype (z : WideJob p d b) (i : Fin (axes z)) :
    Fintype (((engine p d b).grid z) i) :=
  blockFintype ((engine p d b).part z) (((settings (p:=p) (d:=d) (b:=b)).design d z).moduli) i

private def liveDecidableEq (z : WideJob p d b) (i : Fin (axes z)) :
    DecidableEq (((engine p d b).grid z) i) :=
  blockDecidableEq ((engine p d b).part z) (((settings (p:=p) (d:=d) (b:=b)).design d z).moduli) i
private theorem transfer_depth {a b : ℕ} (h : a = b) (u v : ℕ → ℝ) :
    u a ≤ v a → u b ≤ v b := by
  cases h
  exact id
theorem reachScan_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), F.alpha z.val.n ≤ 1 → sparseJ z j →
        (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
          (RAM.limit n : ℝ)^k * ((z.val.packs : ℝ)+1) ≤ 2*layerUnit F z j := by
  filter_upwards [Row.reachScan_limit_rate_eventually k,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hn he
  intro p d b hp F z hz rev j ha hs
  subst n
  let (i : Fin (axes z)) : Fintype (((engine p d b).grid z) i) := liveFintype z i
  let (i : Fin (axes z)) : DecidableEq (((engine p d b).grid z) i) := liveDecidableEq z i
  have ht := hn (rate_bounds F z he ha) (ratePlans z) (ratePlans_large z he)
    (heightJ_le z j) hs.1 (startSet z rev j) (startSet_thin z rev j)
  let U (D : ℕ) : ℝ :=
    (Row.reachScanCost (ratePlans z) (b0 (heightJ z j) D (ell z.val.n))
      (startSet z rev j) : ℝ) * (RAM.limit z.val.n : ℝ)^k * (z.val.P.r : ℝ) * (H z.val.n : ℝ)
  let V (D : ℕ) : ℝ :=
    (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
      SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
        (F.alpha z.val.n) (heightJ z j)
  have ht₁ : U (ratePlans z).length ≤ V (ratePlans z).length := ht
  have ht₂ : U (2*clockAt z) ≤ V (2*clockAt z) :=
    transfer_depth (ratePlans_length z) U V ht₁
  have hu : (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
      (RAM.limit z.val.n : ℝ)^k * (z.val.P.r : ℝ) ≤ layerUnit F z j := by
    unfold layerUnit
    apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
    exact ht₂
  have hp' : (z.val.packs:ℝ)+1 ≤ 2*(z.val.P.r:ℝ) := by
    exact_mod_cast packs_succ_le_rows z
  have hpos : 0 ≤ (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
      (RAM.limit z.val.n : ℝ)^k := by positivity
  calc
    _ ≤ ((Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
        (RAM.limit z.val.n : ℝ)^k) * (2*(z.val.P.r:ℝ)) :=
      mul_le_mul_of_nonneg_left hp' hpos
    _ = 2*((Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
        (RAM.limit z.val.n : ℝ)^k * (z.val.P.r:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num)

end
end BSV2.RAM.Main.Job.WideJob





