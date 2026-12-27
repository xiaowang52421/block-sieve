import BSV2.LunaSelectAPRScanLimit

/-! The guarded search uses the sharper cutoff on successful large inputs.
The scan itself still returns the last successful index. -/
namespace BSV2.RAM
open Expr Cost
variable {n B : ℕ}

def tightParameter (n : ℕ) :=
  if ell n^3 < H n ∧ 113 ≤ ell n then sharpParameter n else 0

def tightScan : Expr :=
  branch (op .lt (reg 0) (reg 2))
    (branch (op .lt (reg 1) (lit 113)) (lit 0)
      (save tightLimitE (save (thresholdAt 4) selectL)))
    (lit 0)

theorem tight_guard_n (h : ell n^3 < H n) : 4 ≤ n := by
  have he : 0 < (ell n)^3 := pow_pos (ell_pos n) _
  have hh : 2 ≤ H n := by omega
  have hn : 0<n := by
    by_contra hn
    have hz : n=0 := by omega
    subst n
    have hz' : H 0 = 1 := rfl
    omega
  exact Nat.le_sqrt.mp (hh.trans (height_le hn))

theorem tight_product_fits (h : 113 ≤ ell n) (hg : ell n^3 < H n)
    (hn : 0<n) (hB : (n+2)^3 ≤ B) : threshold n * sharpLimit n ≤ B := by
  have he : 112*(ell n)^2 ≤ ell n^3 := by
    calc
      _ = (ell n)^2*112 := by ring
      _ ≤ (ell n)^2*ell n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hd : sharpLimit n ≤ limit n :=
    (sharpLimit_pow n).trans (Nat.pow_le_pow_right (by decide) he)
  exact (Nat.mul_le_mul_left _ hd).trans (threshold_fits hg hn hB)

theorem searchCost_gap {d D q : ℕ} (hd : d<D) (hq : q≤D) :
    q + searchCost d ≤ searchCost D := by
  have h1 := Nat.mul_le_mul_left D (show d+1 ≤ D by omega)
  have h2 := Nat.mul_le_mul_right d (show d ≤ D by omega)
  have h3 : d^2+D ≤ D^2 := by nlinarith only [h1,h2]
  have h4 := Nat.pow_le_pow_left hd.le 3
  unfold searchCost
  nlinarith only [h3,h4,hd,hq]

theorem tight_cost_gap (h : 113 ≤ ell n) :
    200*(ell n+1)+searchCost (sharpLimit n) ≤ searchCost (limit n) := by
  have he : 112*(ell n)^2 < ell n^3 := by
    have hh := Nat.mul_lt_mul_of_pos_right (show 112 < ell n by omega)
      (pow_pos (ell_pos n) 2)
    nlinarith only [hh]
  have hd : sharpLimit n < limit n :=
    (sharpLimit_pow n).trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) he)
  have he' : 8+ell n ≤ ell n^3 := by
    have hh := Nat.mul_le_mul_right ((ell n)^2) (show 2 ≤ ell n by omega)
    nlinarith only [hh,h]
  apply searchCost_gap hd
  calc
    _ ≤ 2^8 * 2^(ell n) := Nat.mul_le_mul (by decide) (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = 2^(8+ell n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he'

theorem tight_scan_fast_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3≤B)
    (h : ell n^3 < H n ∧ 113 ≤ ell n) :
    Runs m (discoveryFrame s n) B (200*(ell n+1)+searchCost (sharpLimit n))
      (tightParameter n) tightScan := by
  let v := discoveryFrame s n
  have hb := (scale_small hB).2.2
  have hh := (height_le hn).trans (Nat.sqrt_le_self n)
  have hc := result_le (cube_ok m (push (push s n.sqrt) (H n)) hn hB)
  have a : Runs m v B 1 (ell n^3) (reg 0) := reg_ok _ _ (s:=v) hc
  have b : Runs m v B 1 (H n) (reg 2) := reg_ok _ _ (s:=v) (by change H n ≤ B; omega)
  have tst := lt_ok a b (by omega)
  have hl := (ell_le_height n).trans (Nat.succ_le_succ hh)
  have c : Runs m v B 1 (ell n) (reg 1) := reg_ok _ _ (s:=v) (by change ell n ≤ B; omega)
  have h113 : 113 ≤ B := by
    have h4 := tight_guard_n h.1
    have h6 := Nat.pow_le_pow_left (show 6 ≤ n+2 by omega) 3
    omega
  have tst' := lt_ok c (lit_ok m v h113) (by omega)
  rw [ite_eq_right (show ¬ell n < 113 by omega)] at tst'
  have hd := tight_product_fits h.2 h.1 hn hB
  have u := tightLimit_ok m v hn hB rfl h
  have e := threshold_ok m (push v (sharpLimit n)) 4 (n:=n) rfl hB
  have z := select_ok m v (T:=threshold n) (D:=sharpLimit n) (Nat.succ_pos _) hd
  unfold tightParameter
  rw [ite_eq_left h]
  exact (yes_ok tst (by simp [h.1])
    (no_ok tst' (lit 0) (save_ok u (save_ok e z))) (lit 0)).mono (by omega)

theorem tight_scan_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3≤B) :
    Runs m (discoveryFrame s n) B (18+searchCost (limit n)) (tightParameter n) tightScan := by
  let v := discoveryFrame s n
  have hb := (scale_small hB).2.2
  have hh := (height_le hn).trans (Nat.sqrt_le_self n)
  have hc := result_le (cube_ok m (push (push s n.sqrt) (H n)) hn hB)
  have a : Runs m v B 1 (ell n^3) (reg 0) := reg_ok _ _ (s:=v) hc
  have b : Runs m v B 1 (H n) (reg 2) := reg_ok _ _ (s:=v) (by change H n ≤ B; omega)
  have tst := lt_ok a b (by omega)
  by_cases h : ell n^3 < H n
  · by_cases h' : 113 ≤ ell n
    · have r := tight_scan_fast_ok m s hn hB ⟨h,h'⟩
      exact r.mono (by have := tight_cost_gap h'; omega)
    · have hl := (ell_le_height n).trans (Nat.succ_le_succ hh)
      have c : Runs m v B 1 (ell n) (reg 1) := reg_ok _ _ (s:=v) (by change ell n ≤ B; omega)
      have h113 : 113 ≤ B := by
        have h4 := tight_guard_n h
        have h6 := Nat.pow_le_pow_left (show 6 ≤ n+2 by omega) 3
        omega
      have tst' := lt_ok c (lit_ok m v h113) (by omega)
      rw [ite_eq_left (show ell n < 113 by omega)] at tst'
      unfold tightParameter
      rw [ite_eq_right (show ¬(ell n^3 < H n ∧ 113 ≤ ell n) by omega)]
      exact (yes_ok tst (by simp [h])
        (yes_ok tst' (by decide) (lit_ok m v (by omega)) _) (lit 0)).mono (by omega)
  · rw [ite_eq_right h] at tst
    unfold tightParameter
    rw [ite_eq_right (show ¬(ell n^3 < H n ∧ 113 ≤ ell n) by omega)]
    exact (no_ok tst (branch (op .lt (reg 1) (lit 113)) (lit 0)
      (save tightLimitE (save (thresholdAt 4) selectL))) (lit_ok m v (by omega))).mono (by omega)

end BSV2.RAM


