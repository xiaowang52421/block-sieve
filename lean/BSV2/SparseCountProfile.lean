import BSV2.SparseCountBounds

/-!
Conversion to the common sparse transform profile. The comparison is
uniform throughout 1/2 ≤ α ≤ 1. Both dense fallback cases are included.
-/
namespace BSV2.SparseCount
open Real
variable {G H ell i b h D d k s V A : ℕ} {α : ℝ}

noncomputable def sqRatio (H h : ℕ) : ℝ := ((H:ℝ)/(1+h))^2

theorem profile_eq (H h : ℕ) (α : ℝ) :
    Cost.profile H α h = min ((H:ℝ)^α) ((sqRatio H h)^α) := by
  rw [Cost.profile,sqRatio,rpow_mul (by positivity),rpow_two]

theorem profile_nonneg (H h : ℕ) (α : ℝ) : 0 ≤ Cost.profile H α h := by
  unfold Cost.profile
  positivity

theorem ratio_le (hv : V*(h+1)^2 ≤ A*H^2) : (V:ℝ) ≤ (A:ℝ) * sqRatio H h := by
  rw [sqRatio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),add_comm (1:ℝ)]
  exact_mod_cast hv

theorem sqRatio_le (hh : H < h^2) : sqRatio H h ≤ (H:ℝ) := by
  have hbase : H ≤ (h+1)^2 := hh.le.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have he : H^2 ≤ H*(h+1)^2 := by rw [sq H]; exact Nat.mul_le_mul_left _ hbase
  rw [sqRatio,div_pow,div_le_iff₀ (by positivity),add_comm (1:ℝ)]
  exact_mod_cast he

theorem profile_sparse (ha : 0 ≤ α) (hh : H < h^2) :
    Cost.profile H α h = (sqRatio H h)^α := by
  rw [profile_eq,min_eq_right (rpow_le_rpow (by unfold sqRatio; positivity) (sqRatio_le hh) ha)]

theorem power_product {x a y : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (hy : 0 ≤ y)
    (hle : x ≤ a*y) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    x^α ≤ a * y^α := by
  calc
    _ ≤ (a*y)^α := rpow_le_rpow hx hle h0
    _ = a^α * y^α := mul_rpow (by linarith) hy
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le ha h1) (rpow_nonneg hy _)

theorem power_profile (ha : 0 ≤ α) (ha' : α ≤ 1) (hA : 1 ≤ A)
    (hv1 : V ≤ A*H) (hv2 : V*(h+1)^2 ≤ A*H^2) :
    (V:ℝ)^α ≤ (A:ℝ)*Cost.profile H α h := by
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  rw [profile_eq,mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (power_product (by positivity) hA' (by positivity) (by exact_mod_cast hv1) ha ha')
    (power_product (by positivity) hA' (by unfold sqRatio; positivity) (ratio_le hv2) ha ha')

theorem profile_unit (ha : 0 ≤ α) (ha' : α ≤ 1) (hH : 1 ≤ H) (hh : h ≤ H) :
    1 ≤ 4*Cost.profile H α h := by
  have h1 : 1*(h+1)^2 ≤ 4*H^2 := by
    rw [one_mul,show 4*H^2 = (2*H)^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  simpa only [Nat.cast_one,one_rpow,Nat.cast_ofNat] using
    power_profile ha ha' (by decide : 1 ≤ 4) (by omega) h1

theorem dense_dimension (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hd : h^2 ≤ H ∨ (divisor D ell ≤ h ∧ G ≤ 2^root G ell (b0 h D ell))) :
    (G+1)*(h+1)^2 ≤ (3*spread D ell)*H^2 := by
  have h4 := spread_one D he
  rcases hd with hs | ⟨hh',hr⟩
  · have h1 : (h+1)^2 ≤ 4*H := by
      by_cases hz : h = 0
      · subst h
        simp only [zero_add, one_pow]
        omega
      calc
        _ ≤ (2*h)^2 := Nat.pow_le_pow_left (by omega) _
        _ = 4*h^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hs
    calc
      _ ≤ 3*H*(4*H) := Nat.mul_le_mul (by omega) h1
      _ = 3*4*H^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
  · have h1 : 0 < (2:ℕ)^root G ell (b0 h D ell) := by positivity
    calc
      _ ≤ (3*2^root G ell (b0 h D ell))*(h+1)^2 := Nat.mul_le_mul_right _ (by omega)
      _ = 3*(2^root G ell (b0 h D ell)*(h+1)^2) := Nat.mul_assoc .. 
      _ ≤ 3*(spread D ell*H^2) := Nat.mul_le_mul_left _ (root_diameter he hH hG hh hh')
      _ = _ := (Nat.mul_assoc ..).symm

theorem dense_profile (ha : 0 ≤ α) (ha' : α ≤ 1)
    (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hd : h^2 ≤ H ∨ (divisor D ell ≤ h ∧ G ≤ 2^root G ell (b0 h D ell))) :
    ((G:ℝ)+1)^α ≤ 3*(spread D ell:ℝ)*Cost.profile H α h := by
  have h4 := spread_one D he
  have hp : G+1 ≤ 3*spread D ell*H := by
    exact (by omega : G+1 ≤ 3*H).trans (Nat.mul_le_mul_right _ (by omega))
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
    power_profile ha ha' (by omega : 1 ≤ 3*spread D ell) hp (dense_dimension he hH hG hh hd)

theorem square_to_root (hbound : s^2*d*(h+1)^2 ≤ (A*k*H)^2) :
    (s:ℝ)*√(d:ℝ) ≤ (A:ℝ)*k*((H:ℝ)/(1+h)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),add_comm (1:ℝ)]
  exact_mod_cast hbound

theorem split_power {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x^a = √x * x^(a-1/2) := by
  rw [sqrt_eq_rpow,← rpow_add hx,show (1:ℝ)/2+(a-1/2)=a by ring]

theorem active_profile (ha : (1:ℝ)/2 ≤ α) (ha' : α ≤ 1)
    (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hs : H < h^2) (hb : divisor D ell ≤ h)
    (hd : 0 < d) (hcap : d ≤ 2^root G ell (b0 h D ell)) :
    ((G/d:ℕ):ℝ)*(d:ℝ)^α ≤
      (ratioCost D ell:ℝ)*spread D ell*need ell (b0 h D ell) d*Cost.profile H α h := by
  have h1 := square_to_root (scale_square he hG hb hd)
  have h2 : (1:ℝ) ≤ spread D ell := by
    exact_mod_cast (by decide : 1 ≤ (4:ℕ)).trans (spread_one D he)
  have h3 : (d:ℝ)^(α-1/2) ≤ (spread D ell:ℝ)*(sqRatio H h)^(α-1/2) :=
    power_product (by positivity) h2 (by unfold sqRatio; positivity)
      (ratio_le (scale_diameter he hH hG hh hb hcap)) (by linarith) (by linarith)
  have hq : 0 < sqRatio H h := by unfold sqRatio; positivity
  have heq : Cost.profile H α h = ((H:ℝ)/(1+h)) * (sqRatio H h)^(α-1/2) := by
    rw [profile_sparse (by linarith) hs,split_power hq]
    change √(((H:ℝ)/(1+h))^2) * _ = _
    rw [sqrt_sq (by positivity)]
  rw [split_power (by positivity : (0:ℝ) < d),← mul_assoc,heq]
  exact (mul_le_mul h1 h3 (by positivity) (by positivity)).trans_eq (by ring)

theorem scale_profile (ha : (1:ℝ)/2 ≤ α) (ha' : α ≤ 1)
    (he : 1 ≤ ell) (hH : 1 ≤ H) (hG : G ≤ 2*H)
    (hh : h ≤ H) (hs : H < h^2) (hb : divisor D ell ≤ h)
    (hi : i ∈ validScales G ell (b0 h D ell)) :
    ((G/2^i:ℕ):ℝ)*((2^i:ℕ):ℝ)^α ≤
      (ratioCost D ell:ℝ)*spread D ell*need ell (b0 h D ell) (2^i)*Cost.profile H α h :=
  active_profile ha ha' he hH hG hh hs hb (by positivity)
    (Nat.pow_le_pow_right (by decide) (mem_validScales.mp hi).1.2)

end BSV2.SparseCount
