import Std

/-!
  Local identities and finite inequalities for the linear block convolution study.
  Lean 4.36, Std only. No spectral duality, CAT(0) theorem, distributional bound
  or uniform asymptotic algorithm is assumed to have been formalized here.
-/
namespace BlockGeometry

/-- CN for AB and the quadrilateral inequality give the two distances to M.
All rational variables here are squared lengths. -/
theorem quad_bound (ab ac ad bc bd cd mc md l u : Rat)
    (hquad : ad+bc ≤ ab+bd+cd+ac)
    (hc : 4*mc ≤ 2*ac+2*bc-ab)
    (hd : 4*md ≤ 2*ad+2*bd-ab)
    (hac : ac ≤ u) (hbd : bd ≤ u) (hcd : cd ≤ l) :
    2*(mc+md) ≤ l+4*u := by
  grind

/-- λ + 2μ²/λ at λ=63/64, μ=1/64. -/
theorem round_radius :
    (63/64:Rat)^2 + 4*(1/64:Rat)^2 <
    ((63/64:Rat) + 2*(1/64:Rat)^2/(63/64))^2 := by
  grind

theorem strict_weight :
    2*(1/64:Rat)^2/(63/64)+2*(1/64/32/128:Rat) <
    (1/64/16:Rat) := by
  grind

/-- Costs are global base-two logs, D denotes β log₂ N. -/
theorem either_cut (P Q H D : Rat)
    (hpos : 0 < D) (h : 63*P+Q ≤ 63*H+D/16) :
    Q ≤ D/4 ∨ P < H-6*D/(64*32) := by
  grind

theorem lifted_column (Q D : Rat) (hpos : 0 < D)
    (h : Q ≤ 7*D/32) : Q + D/(64*32*8) ≤ D/4 := by
  grind

theorem lifted_row (P Q H D : Rat) (hpos : 0 < D)
    (hp : 63*P+Q ≤ 63*H+D/16+D/(32*8))
    (hq : 7*D/32 < Q) :
    P + D/(64*32*8) ≤ H-4*D/(64*32) := by
  grind

theorem row_restore_gap (u tau : Rat) (h : 1 < tau*u) :
    (1-2*tau)*u < u-1 := by
  grind

theorem tag_uniqueness (x y a : Int)
    (hx : a ≤ x ∧ x ≤ a+8) (hy : a ≤ y ∧ y ≤ a+8)
    (he : x % 16 = y % 16) : x = y := by
  omega

theorem small_box (n m T a b z : Nat) (hm : m*m ≤ n)
    (hT : 0 < T) (ha : a ≤ m/T) (hb : b ≤ m) (hz : z ≤ T) :
    a*b*z ≤ n := by
  rw [Nat.mul_right_comm]
  have hz' : a*z ≤ m := Nat.le_trans (Nat.mul_le_mul_left a hz)
    ((Nat.le_div_iff_mul_le hT).mp ha)
  exact Nat.le_trans (Nat.mul_le_mul hz' hb) hm

theorem tangent_difference (n a j : Nat) :
    n*a*a + n*j*(a+j) = n*a*(a+j) + n*j*j := by
  grind

theorem lower_band (n w a j c z : Nat) (ha : 0 < a) (h : n < w+z*(a+j)*c) :
    n*a^2 < z*c*a^3+w*a^2+n*j*a := by
  have hw := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos ha (n:=2))
  have eq : (w+z*(a+j)*c)*a^2 = z*c*a^3+w*a^2+z*j*c*a^2 := by grind
  rw [eq] at hw
  by_cases ht : z*a*c ≤ n
  · have hl := Nat.mul_le_mul_right (j*a) ht
    have eq' : z*a*c*(j*a) = z*j*c*a^2 := by grind
    rw [eq'] at hl
    rw [Nat.mul_assoc n j a]
    omega
  · have hl := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge ht)
        (Nat.pow_pos ha (n:=2))
    have eq' : z*a*c*a^2 = z*c*a^3 := by grind
    rw [eq'] at hl
    omega

theorem upper_band (n a j c z b : Nat) (h : z*(a+j)*c ≤ n) (hj : j ≤ b) :
    z*c*a^3+n*j*a ≤ n*a^2+n*b^2 := by
  by_cases h0 : a = 0
  · simp [h0]
  have hx := Nat.mul_le_mul_right (a^3) h
  have ht := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hj 2)
  suffices good : z*c*a^3+n*j*a ≤ n*a^2+n*j^2 by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+j by omega)
  have l : (z*c*a^3+n*j*a)*(a+j) =
           z*(a+j)*c*a^3 + n*j*a*(a+j) := by grind
  have r : (n*a^2+n*j^2)*(a+j) =
           n*a^3 + n*j*a*(a+j) + n*j^3 := by grind
  rw [l, r]
  omega

end BlockGeometry

