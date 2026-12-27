import BSV2.LunaRateVDensePoly

/-! Convert the cost of the fixed quotient and remainder to local grid budgets. -/
namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.ShortCost

theorem gate_reduce_smallcost {e ell : ℕ} (h : 0 < ell) (he : e ≤ 2^(7*ell^3)) :
    gateLimit (2*e)+reduceLimit (2*e) ≤ (2:ℕ)^206*e*ell^102 := by
  have hp : 0 < ell^3 := pow_pos h _
  have hh : 7*ell^3+1 ≤ 8*ell^3 := by omega
  calc
    _ ≤ 2^104*e*(7*ell^3+1)^34 := gate_reduce_pow he
    _ ≤ 2^104*e*(8*ell^3)^34 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

theorem gate_reduce_smallcost_unit {e ell : ℕ} (h : 2 ≤ ell) (he : e ≤ 2^(7*ell^3)) :
    gateLimit (2*e)+reduceLimit (2*e) ≤ e*ell^308 := by
  calc
    _ ≤ 2^206*e*ell^102 := gate_reduce_smallcost (by omega) he
    _ ≤ ell^206*e*ell^102 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
    _ = _ := by rw [show (308:ℕ)=206+102 by decide, pow_add]; ring

theorem gate_reduce_logcost {e L a : ℕ} (h : 0 < L) (he : e ≤ 2^(a*L*bits L)) :
    gateLimit (2*e)+reduceLimit (2*e) ≤ (2:ℕ)^104*(a+1)^34*e*L^68 := by
  have hb : bits L ≤ L := Nat.log_lt_self 2 h.ne'
  have hp : 0 < L^2 := pow_pos h _
  have hh : a*L*bits L+1 ≤ (a+1)*L^2 := by
    have ht := Nat.mul_le_mul_left (a*L) hb
    nlinarith only [ht, hp]
  calc
    _ ≤ 2^104*e*(a*L*bits L+1)^34 := gate_reduce_pow he
    _ ≤ 2^104*e*((a+1)*L^2)^34 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

end BSV2.Appendix.Product.Tape.Fixed
