import BSV2.LunaReachVDenseBounds

/-! Absorb the dense tick's polynomial overhead into a fixed power of the control parameter. -/
namespace BSV2.RAM.Gen.ListedGrid
open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid
open BSV2.Appendix.Gen.Emit.Bank BSV2.ShortCost
noncomputable section
variable {b G : ℕ} [NeZero b] {α : ℝ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {E : Type}

def denseTickExponent (a f : ℕ) : ℕ := a+102+(2*(f+2^104*8^34)+1)

private theorem absorbTranspose {z d l t v q : ℝ} (ht : t ≤ z*d*l) (hv : v ≤ z)
    (hz : 0 ≤ z) (hl : 1 ≤ l) (hq : 2*d+1 ≤ q) :
    2*t+v ≤ z*l*q := by
  calc
    _ ≤ 2*(z*d*l)+z := add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) hv
    _ ≤ 2*(z*d*l)+z*l := by
      apply add_le_add (le_refl _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hl hz
    _ = (z*l)*(2*d+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (mul_nonneg hz (zero_le_one.trans hl))
theorem ticksSize_poly (U : UniformShear b α) (ha : 0 ≤ α)
    (a ell e n : ℕ) (hell : 2 ≤ ell) (he : e ≤ 2^(7*ell^3)) (hn : n ≤ ell^a)
    (C : Radix.Letters I) (T : ℕ → ∀ i, Sync.Tick E (I i)) :
    (ticksSize U e C T n : ℝ) ≤
      (total I : ℝ)*e*((G:ℝ)+1)^α*(ell:ℝ)^(denseTickExponent a U.factor) ∧
    ((2*ticksSize U e C T n+total I*e : ℕ) : ℝ) ≤
      (total I : ℝ)*e*((G:ℝ)+1)^α*(ell:ℝ)^(denseTickExponent a U.factor) := by
  have hb : bits e ≤ 8*ell^3 := by
    have h := Nat.log_mono_right (b:=2) he
    rw [Nat.log_pow (by decide : 1<2)] at h
    have hp : 0 < ell^3 := by positivity
    unfold bits
    omega
  have hb' : (bits e:ℝ)^34 ≤ (8:ℝ)^34*(ell:ℝ)^102 := by
    have hh : (bits e)^34 ≤ (8:ℕ)^34*ell^102 := by
      calc
        _ ≤ (8*ell^3)^34 := Nat.pow_le_pow_left hb _
        _ = _ := by rw [mul_pow,← pow_mul]
    exact_mod_cast hh
  have hE : 1 ≤ (ell:ℝ) := by exact_mod_cast (by omega : 1 ≤ ell)
  have hE' : 1 ≤ (ell:ℝ)^102 := one_le_pow₀ hE
  have hq : 1 ≤ ((G:ℝ)+1)^α := Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 G) ha
  let Z : ℝ := (total I : ℝ)*e*((G:ℝ)+1)^α
  let D : ℝ := (U.factor:ℝ)+2^104*8^34
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZ' : (total I:ℝ)*e ≤ Z := by
    exact le_mul_of_one_le_right (by positivity) hq
  have hD : (U.factor:ℝ)+2^104*(bits e:ℝ)^34 ≤ D*(ell:ℝ)^102 := by
    calc
      _ ≤ (U.factor:ℝ)+2^104*((8:ℝ)^34*(ell:ℝ)^102) := by gcongr
      _ ≤ (U.factor:ℝ)*(ell:ℝ)^102+2^104*((8:ℝ)^34*(ell:ℝ)^102) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hE'
      _ = _ := by dsimp [D]; ring
  have hT : (ticksSize U e C T n : ℝ) ≤ Z*D*(ell:ℝ)^(a+102) := by
    calc
      _ ≤ (n:ℝ)*Z*((U.factor:ℝ)+2^104*(bits e:ℝ)^34) := by
        simpa only [Z,mul_assoc] using ticksSize_bound U ha e C T n
      _ ≤ (ell:ℝ)^a*Z*(D*(ell:ℝ)^102) := by
        gcongr
        · exact_mod_cast hn
      _ = _ := by rw [pow_add]; ring
  let c := 2*(U.factor+2^104*8^34)+1
  have hc : 2*D+1 ≤ (ell:ℝ)^c := by
    have hh : c ≤ ell^c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hell c)
    have hh' : 2*(U.factor+2^104*8^34)+1 ≤ ell^c := hh
    dsimp [D]
    exact_mod_cast hh'
  have he' : 1 ≤ (ell:ℝ)^(a+102) := one_le_pow₀ hE
  have hFull : ((2*ticksSize U e C T n+total I*e : ℕ) : ℝ) ≤
      Z*(ell:ℝ)^(denseTickExponent a U.factor) := by
    have h := absorbTranspose hT hZ' hZ he' hc
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change 2*(ticksSize U e C T n : ℝ)+(total I : ℝ)*e ≤ _
    calc
      _ ≤ Z*(ell:ℝ)^(a+102)*(ell:ℝ)^c := h
      _ = _ := by
        change _ = Z*(ell:ℝ)^(a+102+c)
        rw [pow_add]
        ring
  have hsmall : (ticksSize U e C T n : ℝ) ≤
      ((2*ticksSize U e C T n+total I*e : ℕ) : ℝ) := by
    exact_mod_cast (show ticksSize U e C T n ≤ 2*ticksSize U e C T n+total I*e by omega)
  exact ⟨hsmall.trans hFull,hFull⟩

end
end BSV2.RAM.Gen.ListedGrid



