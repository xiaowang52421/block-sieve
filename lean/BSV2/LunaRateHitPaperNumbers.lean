import BSV2.SparseCountLocator

/-! Real thresholds of the multiscale localization lemma. -/
namespace BSV2.SparseCount.PaperHit
open Real
noncomputable section

def cutoff (ell d : ℕ) : ℝ := 64 * Real.sqrt ((d:ℝ) * ell)

def required (ell b d : ℕ) : ℕ :=
  ⌈(b:ℝ) / (8*64*(ell:ℝ)^((3:ℝ)/2)*Real.sqrt (d:ℝ))⌉₊

def rootThreshold (G ell b : ℕ) : ℝ :=
  (4*64*(G:ℝ)*Real.sqrt (ell:ℝ)/(b:ℝ))^2

theorem cutoff_bounds (ell d : ℕ) :
    (line ell d:ℝ) ≤ cutoff ell d ∧ cutoff ell d < (line ell d:ℝ)+1 := by
  have h1 : (line ell d)^2 ≤ 64^2*d*ell := by
    simpa only [line, pow_two ((64^2*d*ell).sqrt)] using Nat.sqrt_le (64^2*d*ell)
  have h2 : 64^2*d*ell < (line ell d+1)^2 := by
    simpa only [line, pow_two ((64^2*d*ell).sqrt+1), Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (64^2*d*ell)
  have h1' : (line ell d:ℝ)^2 ≤ (64:ℝ)^2*d*ell := by exact_mod_cast h1
  have h2' : (64:ℝ)^2*d*ell < ((line ell d:ℝ)+1)^2 := by exact_mod_cast h2
  have hs : (Real.sqrt ((d:ℝ)*ell))^2 = (d:ℝ)*ell :=
    Real.sq_sqrt (by positivity)
  have ht : 0 ≤ Real.sqrt ((d:ℝ)*ell) := Real.sqrt_nonneg _
  have h0 : 0 ≤ (line ell d:ℝ) := by positivity
  unfold cutoff
  constructor <;> nlinarith

theorem hit_threshold (ell d : ℕ) (z : ℤ) :
    (line ell d:ℤ) < z ↔ cutoff ell d < (z:ℝ) := by
  obtain ⟨h1,h2⟩ := cutoff_bounds ell d
  constructor
  · intro h
    have : (line ell d:ℝ)+1 ≤ (z:ℝ) := by exact_mod_cast h
    exact h2.trans_le this
  · intro h
    have : (line ell d:ℝ) < (z:ℝ) := h1.trans_lt h
    exact_mod_cast this

theorem power_square (ell : ℕ) :
    ((ell:ℝ)^((3:ℝ)/2))^2 = (ell:ℝ)^3 := by
  rw [← Real.rpow_mul_natCast (by positivity),
    show (3:ℝ)/2 * (2:ℕ) = (3:ℕ) by norm_num, Real.rpow_natCast]

theorem required_le_iff {ell b d : ℕ} (he : 0 < ell) (hb : 0 < b)
    (hd : 0 < d) (a : ℕ) :
    required ell b d ≤ a ↔ need ell b d ≤ a := by
  have hden : 0 < (8:ℝ)*64*(ell:ℝ)^((3:ℝ)/2)*Real.sqrt (d:ℝ) := by positivity
  have hsq : ((8:ℝ)*64*(ell:ℝ)^((3:ℝ)/2)*Real.sqrt (d:ℝ))^2 =
      (8*64:ℝ)^2*(ell:ℝ)^3*d := by
    rw [mul_pow, mul_pow, power_square, Real.sq_sqrt (by positivity)]
  rw [required, Nat.ceil_le, need_le_iff he hb hd]
  rw [div_le_iff₀ hden]
  constructor
  · intro h
    have h' := (sq_le_sq₀ (by positivity : (0:ℝ) ≤ b)
      (by positivity : (0:ℝ) ≤ (a:ℝ)*(8*64*(ell:ℝ)^((3:ℝ)/2)*Real.sqrt d))).mpr h
    rw [mul_pow, hsq] at h'
    exact_mod_cast (show (b:ℝ)^2 ≤ (8*64:ℝ)^2*(ell:ℝ)^3*d*(a:ℝ)^2 by nlinarith only [h'])
  · intro h
    have h' : (b:ℝ)^2 ≤ (8*64:ℝ)^2*(ell:ℝ)^3*d*(a:ℝ)^2 := by exact_mod_cast h
    apply (sq_le_sq₀ (by positivity : (0:ℝ) ≤ b)
      (by positivity : (0:ℝ) ≤ (a:ℝ)*(8*64*(ell:ℝ)^((3:ℝ)/2)*Real.sqrt d))).mp
    rw [mul_pow, hsq]
    nlinarith only [h']

theorem required_eq {ell b d : ℕ} (he : 0 < ell) (hb : 0 < b) (hd : 0 < d) :
    required ell b d = need ell b d :=
  le_antisymm ((required_le_iff he hb hd _).mpr le_rfl)
    ((required_le_iff he hb hd _).mp le_rfl)

theorem root_le_iff {G ell b : ℕ} (hb : 0 < b) (j : ℕ) :
    root G ell b ≤ j ↔ rootThreshold G ell b ≤ ((2^j:ℕ):ℝ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hsq : ((4:ℝ)*64*G*Real.sqrt (ell:ℝ))^2 =
      ((4*64:ℕ):ℝ)^2*(G:ℝ)^2*ell := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [root_minimal G ell hb]
  unfold rootThreshold
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hb'), hsq]
  unfold mass
  norm_cast

end
end BSV2.SparseCount.PaperHit

