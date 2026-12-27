import BSV2.LunaRateWorkspaceLayers
import BSV2.AxisSupply
import BSV2.Labels

/-! The primitive layer bound for axes of the constructed global design. -/
namespace BSV2.Sync
variable {p ν n L S : ℕ}

theorem workspace_axis_layers (D : Supply.Design p ν n L S) (hE : Local (AdjoinRoot D.poly))
    (i : Fin D.moduliList.length) :
    LayerSpace (2*(2409*(1+Nat.clog 2 (D.moduli.q i)))) (16*D.moduli.q i)
      (D.moduli.axisPhase D.data.F i).forwardMatrix.mulVec :=
  workspace_prime_layers _ hE (D.moduli.prime i) (Cost.radix_choice p)
    (fun _ => Workspace.padPhase D (D.axis_le i))

theorem workspace_depth_log (hq : 2 ≤ n) :
    (2*(2409*(1+Nat.clog 2 n)):ℕ) ≤ (4818*(2+Real.logb 2 (n:ℝ)):ℝ) := by
  have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hp : (2:ℝ)^((Nat.clog 2 n).pred) ≤ (n:ℝ) := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self 2 (by omega : 1<n)).le
  have hl := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) (by positivity) hp
  rw [BSV2.log2pow] at hl
  have he : ((Nat.clog 2 n).pred:ℝ)+1 = (Nat.clog 2 n:ℝ) := by
    exact_mod_cast Nat.succ_pred_eq_of_pos hc
  push_cast
  linarith

end BSV2.Sync
