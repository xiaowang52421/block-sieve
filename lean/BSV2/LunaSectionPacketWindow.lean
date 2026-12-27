import BSV2.LunaSectionPacketSplit
import BSV2.Balance

/-! The full boundary window has width of order the integer square root. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Filter Asymptotics

private theorem width_sqrt_le {n : ℕ} (hm : 0 < n.sqrt) : width n n.sqrt ≤ 36*n.sqrt := by
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ 9*n := (width_bounds hm (Nat.sqrt_le_self _)).2
    _ ≤ 9*(4*n.sqrt^2) := Nat.mul_le_mul_left _ (Cost.n_le_four_sq (Nat.sqrt_pos.mp hm))
    _ = _ := by ring

private theorem window_card_width {n : ℕ} (hm : 36 ≤ n.sqrt) :
    (window n n.sqrt).card = width n n.sqrt := by
  have hp : 0 < n.sqrt := by omega
  have hw : width n n.sqrt ≤ n := (width_sqrt_le hp).trans
    ((Nat.mul_le_mul_right _ hm).trans (Nat.sqrt_le n))
  rw [window, Nat.card_Ioc]
  omega

theorem split_window_bound (b : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop,
      splitCharge n (width n n.sqrt) ≤ (ordinaryFactor*402703310+30000)*36*n.sqrt*ell n^9 ∧
      splitCharge n (window n n.sqrt).card ≤ (ordinaryFactor*402703310+30000)*36*n.sqrt*ell n^9 := by
  filter_upwards [Cost.ell_to_top.eventually (eventually_ge_atTop 256),
    Cost.H_to_top.eventually (eventually_ge_atTop b),
    Cost.sqrt_to_top.eventually (eventually_ge_atTop 36)] with n he hh hm
  have l : Large n b := ⟨he,hb,hh⟩
  have hw : n.sqrt ≤ width n n.sqrt := width_ge l.sqrt_pos le_rfl
  have h : splitCharge n (width n n.sqrt) ≤
      (ordinaryFactor*402703310+30000)*36*n.sqrt*ell n^9 := by
    calc
      _ ≤ (ordinaryFactor*402703310+30000)*(width n n.sqrt)*ell n^9 := split_charge_le l hw
      _ ≤ (ordinaryFactor*402703310+30000)*(36*n.sqrt)*ell n^9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (width_sqrt_le l.sqrt_pos))
      _ = _ := by ring
  exact ⟨h,by rwa [window_card_width hm]⟩

theorem split_window_bigO (b : ℕ) (hb : 2 ≤ b) :
    (fun n : ℕ => (splitCharge n (window n n.sqrt).card : ℝ)) =O[atTop]
      (fun n => (n.sqrt : ℝ)*(ell n : ℝ)^9) := by
  apply IsBigO.of_bound (((ordinaryFactor*402703310+30000)*36 : ℕ) : ℝ)
  filter_upwards [split_window_bound b hb] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h : splitCharge n (window n n.sqrt).card ≤
      ((ordinaryFactor*402703310+30000)*36)*(n.sqrt*ell n^9) := by
    simpa only [mul_assoc] using hn.2
  exact_mod_cast h

end BSV2.RAM.Packets
