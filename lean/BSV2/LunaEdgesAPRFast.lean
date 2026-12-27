import BSV2.LunaSelectAPRScanRate
import BSV2.LunaScaleFastRootOK

/-! Uniform fast initialization and the sharp parameter search. -/
namespace BSV2.RAM
open Expr Cost Filter
variable {n B : ℕ}

def tightFastDiscover : Expr :=
  save fastRoot (save computeHeight (save computeEll (save computeCube tightScan)))

def tightSetupTime (n : ℕ) :=
  1000*(H n+1)^2 + (8*H n+13) + (8*ell n+3) + 5 + 4 +
    200*(ell n+1) + searchCost (sharpLimit n)

theorem tight_scan_all_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3 ≤ B) :
    Runs m (discoveryFrame s n) B (200*(ell n+1)+searchCost (sharpLimit n))
      (tightParameter n) tightScan := by
  by_cases hg : ell n^3 < H n ∧ 113 ≤ ell n
  · exact tight_scan_fast_ok m s hn hB hg
  let v := discoveryFrame s n
  have hb := (scale_small hB).2.2
  have hh := (height_le hn).trans (Nat.sqrt_le_self n)
  have hc := result_le (cube_ok m (push (push s n.sqrt) (H n)) hn hB)
  have a : Runs m v B 1 (ell n^3) (reg 0) := reg_ok _ _ (s:=v) hc
  have b : Runs m v B 1 (H n) (reg 2) := reg_ok _ _ (s:=v) (by change H n ≤ B; omega)
  have tst := lt_ok a b (by omega)
  unfold tightParameter
  rw [ite_eq_right hg]
  by_cases h : ell n^3 < H n
  · have hl := (ell_le_height n).trans (Nat.succ_le_succ hh)
    have c : Runs m v B 1 (ell n) (reg 1) := reg_ok _ _ (s:=v) (by change ell n ≤ B; omega)
    have h113 : 113 ≤ B := by
      have h4 := tight_guard_n h
      have h6 := Nat.pow_le_pow_left (show 6 ≤ n+2 by omega) 3
      omega
    have tst' := lt_ok c (lit_ok m v h113) (by omega)
    rw [ite_eq_left (show ell n < 113 by omega)] at tst'
    exact (yes_ok tst (by simp [h])
      (yes_ok tst' (by decide) (lit_ok m v (by omega)) _) (lit 0)).mono (by omega)
  · rw [ite_eq_right h] at tst
    exact (no_ok tst (branch (op .lt (reg 1) (lit 113)) (lit 0)
      (save tightLimitE (save (thresholdAt 4) selectL))) (lit_ok m v (by omega))).mono (by omega)

theorem tight_fast_discover_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s n) B (tightSetupTime n) (tightParameter n) tightFastDiscover := by
  let u := push s n
  let v := push u n.sqrt
  let w := push v (H n)
  have a := fastRoot_ok m s hn hB
  have b := height_ok m u hn hB
  have c := ell_ok m v hn hB
  have d := cube_ok m w hn hB
  have e := tight_scan_all_ok m u hn hB
  exact (save_ok a (save_ok b (save_ok c (save_ok d e)))).mono (by
    unfold tightSetupTime
    omega)

end BSV2.RAM


