import BSV2.SparseCountAssign

/-!
Integer bounds before taking fractional powers. All exponents of D and ell,
and the constants in the root and scan inequalities are explicit.
-/
namespace BSV2.SparseCount
variable {G H ell i b h D d k s : ℕ}

def spread (D ell : ℕ) := 2^33*(D+1)^2*ell^3
def ratioCost (D ell : ℕ) := 2^17*(D+1)*ell^3

theorem spread_one (D : ℕ) (he : 1 ≤ ell) : 4 ≤ spread D ell := by
  have hp : 0 < (D+1)^2 := by positivity
  have hq : 0 < ell^3 := by positivity
  exact ((by decide : 4 ≤ (2:ℕ)^33).trans (Nat.le_mul_of_pos_right _ hp)).trans
    (Nat.le_mul_of_pos_right _ hq)

theorem root_diameter (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hd : divisor D ell ≤ h) :
    2^(root G ell (b0 h D ell)) * (h+1)^2 ≤ spread D ell * H^2 := by
  let b := b0 h D ell
  have hb := b0_pos he hd
  have hbase := b0_lower he hd
  by_cases hr : 0 < root G ell b
  · have hu := (root_upper hb hr).le
    change 2^root G ell b * b^2 ≤ 2 * ((4*64)^2*G^2*ell) at hu
    calc
      _ ≤ 2^(root G ell b) * (2*divisor D ell*b)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
      _ = (2*divisor D ell)^2 * (2^(root G ell b)*b^2) := by rw [mul_pow,mul_left_comm]
      _ ≤ (2*divisor D ell)^2 * (2 * ((4*64)^2*G^2*ell)) := Nat.mul_le_mul_left _ hu
      _ ≤ (2*divisor D ell)^2 * (2 * ((4*64)^2*(2*H)^2*ell)) := by gcongr
      _ = _ := by unfold divisor spread; ring
  · have hz : root G ell (b0 h D ell) = 0 := Nat.eq_zero_of_not_pos hr
    rw [hz,pow_zero,one_mul]
    calc
      _ ≤ (2*H)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*H^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (spread_one D he)

theorem scale_diameter (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hd : divisor D ell ≤ h) (hcap : d ≤ 2^root G ell (b0 h D ell)) :
    d * (h+1)^2 ≤ spread D ell * H^2 :=
  (Nat.mul_le_mul_right _ hcap).trans (root_diameter he hH hG hh hd)

theorem scan_square (he : 1 ≤ ell) (hG : G ≤ 2*H) (hh : divisor D ell ≤ h)
    (hs : s*d ≤ G) (hk : b0 h D ell ^ 2 ≤ (8*64)^2*ell^3*d*k^2) :
    s^2 * d * (h+1)^2 ≤ (ratioCost D ell * k * H)^2 := by
  let b := b0 h D ell
  have hbase := b0_lower he hh
  have h3 : ell^5 ≤ ell^6 := Nat.pow_le_pow_right he (by decide)
  calc
    _ ≤ s^2 * d * (2*divisor D ell*b)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
    _ = s^2 * d * ((2*divisor D ell)^2 * b^2) := by rw [mul_pow]
    _ ≤ s^2 * d * ((2*divisor D ell)^2 * ((8*64)^2*ell^3*d*k^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
    _ = 2^32 * (D+1)^2 * ell^5 * k^2 * (s*d)^2 := by unfold divisor; ring
    _ ≤ 2^32 * (D+1)^2 * ell^6 * k^2 * (2*H)^2 := by
      have hm := hs.trans hG
      gcongr
    _ = _ := by unfold ratioCost; ring

theorem scale_square (he : 1 ≤ ell) (hG : G ≤ 2*H) (hh : divisor D ell ≤ h) (hd : 0 < d) :
    (G/d)^2 * d * (h+1)^2 ≤ (ratioCost D ell * need ell (b0 h D ell) d * H)^2 :=
  scan_square he hG hh (Nat.div_mul_le_self ..) (need_squared he (b0_pos he hh) hd)

end BSV2.SparseCount
