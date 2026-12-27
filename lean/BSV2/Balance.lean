import BSV2.Scales

/-! Balance by integer shift and ceiling. No real oracle is used for choosing S. -/
namespace BSV2.Cost
open Real Filter
variable {a b n S m : ℕ} {β : ℝ}

def shift (n a b : ℕ) := Nat.log 2 (H n) * a / b
def groupSize (n a b : ℕ) := 2^(shift n a b)
def balanced (n a b : ℕ) := (n.sqrt + groupSize n a b - 1) / groupSize n a b

theorem group_pos (n a b : ℕ) : 0 < groupSize n a b := pow_pos (by decide) _

theorem piecewise_shift {k : ℕ} (hb : 0 < b) : ((k*a/b:ℕ):ℝ) ≤ (k:ℝ)*(a/b:ℝ) ∧
    (k:ℝ)*(a/b:ℝ) < ((k*a/b:ℕ):ℝ) + 1 := by
  rw [← mul_div_assoc,← Nat.cast_mul]
  exact Grid.floor_bracket hb

theorem group_bounds (n : ℕ) (hb : 0 < b) (hβ : β = (a:ℝ)/b) (hu : β ≤ 1) :
    (groupSize n a b:ℝ) ≤ (H n:ℝ)^β ∧ (H n:ℝ)^β ≤ 4*groupSize n a b := by
  have h0 : 0 ≤ β := by rw [hβ]; positivity
  have hh := H_pos n
  let k := Nat.log 2 (H n)
  have h := piecewise_shift (a:=a) (k:=k) hb
  rw [← hβ] at h
  have hs : (groupSize n a b:ℝ) = (2:ℝ)^(((k*a/b:ℕ):ℝ)) := by
    rw [Real.rpow_natCast]; unfold groupSize shift; push_cast; rfl
  have hlo : (2:ℝ)^k ≤ H n := by exact_mod_cast Nat.pow_log_le_self 2 hh.ne'
  have hhi : (H n:ℝ) < (2:ℝ)^(k+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H n)
  rw [hs]
  constructor
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h.1).trans
    rw [Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo h0
  · apply (Real.rpow_le_rpow (by positivity) hhi.le h0).trans
    rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_add,Nat.cast_one]
    have he : ((k:ℝ)+1)*β ≤ 2+((k*a/b:ℕ):ℝ) := by linarith [h.2]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans
    rw [Real.rpow_add (by norm_num),Real.rpow_two]
    norm_num

theorem group_le_height (n : ℕ) (_hb : 0 < b) (ha : a ≤ b) :
    groupSize n a b ≤ H n := by
  have h : shift n a b ≤ Nat.log 2 (H n) := by
    unfold shift
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_left _ ha)
  exact Nat.pow_le_of_le_log (H_pos n).ne' h

theorem ceil_size (n a b : ℕ) :
    n.sqrt ≤ groupSize n a b * balanced n a b ∧
    groupSize n a b * balanced n a b ≤ n.sqrt + groupSize n a b := by
  let D := groupSize n a b
  have hp : 0 < D := group_pos ..
  have h := Nat.lt_mul_div_succ (n.sqrt+D-1) hp
  rw [Nat.mul_add,Nat.mul_one] at h
  have h' := Nat.mul_div_le (n.sqrt+D-1) D
  change n.sqrt ≤ D*((n.sqrt+D-1)/D) ∧ D*((n.sqrt+D-1)/D) ≤ n.sqrt+D
  omega

theorem resolution_balanced (hb : 0 < b) (ha : a ≤ b) (hm : 32*H n ≤ n.sqrt) :
    Resolution n (balanced n a b) := by
  have hg := group_le_height n hb ha
  have hp := group_pos n a b
  have hlo := (ceil_size n a b).1
  refine ⟨?_,?_, hlo.trans (Nat.mul_le_mul_right _ hg)⟩
  · have h1 := (Nat.mul_le_mul_left 32 hg).trans (hm.trans hlo)
    rw [Nat.mul_comm 32] at h1
    exact Nat.le_of_mul_le_mul_left h1 hp
  · let D := groupSize n a b
    have e : 0 < D := hp
    unfold balanced
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul e).mpr
    rw [Nat.succ_mul]
    have h := Nat.le_mul_of_pos_right n.sqrt e
    omega

theorem resolution_eventually :
    ∀ᶠ n in atTop, ∀ a b : ℕ, 0 < b → a ≤ b → Resolution n (balanced n a b) := by
  filter_upwards [H_absorb_nat 32 1] with n hn
  rw [pow_one] at hn
  exact fun _ _ hb ha => resolution_balanced hb ha hn

theorem n_le_four_sq (hn : 0 < n) : n ≤ 4*n.sqrt^2 := by
  have h : n.sqrt + 1 ≤ 2*n.sqrt := by have := Nat.sqrt_pos.mpr hn; omega
  calc
    n ≤ (n.sqrt + 1)*(n.sqrt + 1) := (Nat.lt_succ_sqrt n).le
    _ ≤ (2*n.sqrt)*(2*n.sqrt) := Nat.mul_le_mul h h
    _ = _ := by ring

theorem window_bound {D : ℕ} (hs : Resolution n S) (hm : n.sqrt ≤ D*S) :
    width n S ≤ 36*n.sqrt*D := by
  have h1 : 0 < S := by have := hs.1; omega
  have hn := Nat.sqrt_pos.mp (h1.trans_le hs.2.1)
  have hw := (width_bounds h1 (hs.2.1.trans (Nat.sqrt_le_self _))).2
  apply Nat.le_of_mul_le_mul_right _ h1
  calc
    _ ≤ 9*n := hw
    _ ≤ 9*(4*n.sqrt^2) := Nat.mul_le_mul_left _ (n_le_four_sq hn)
    _ = 36*n.sqrt*n.sqrt := by ring
    _ ≤ 36*n.sqrt*(D*S) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

theorem one_height (n : ℕ) : (1:ℝ) ≤ H n := by exact_mod_cast H_pos n

theorem balance_finite (hs : Resolution n (balanced n a b))
    (hb : 0 < b) (ha : a ≤ b) (hβ : β = (a:ℝ)/b) :
    (balanced n a b:ℝ)*(H n:ℝ)^(2*β) ≤ 8*n.sqrt*(H n:ℝ)^β ∧
    (width n (balanced n a b):ℝ) ≤ 36*n.sqrt*(H n:ℝ)^β := by
  have hu : β ≤ 1 := by
    rw [hβ]
    exact (div_le_one (by positivity : (0:ℝ) < b)).mpr (by exact_mod_cast ha)
  obtain ⟨h1,h2⟩ := group_bounds n hb hβ hu
  obtain ⟨h3,h4⟩ := ceil_size n a b
  have hn := H_pos n
  have hm : H n ≤ n.sqrt := by
    have hp := hs.1.trans hs.2.1
    have hl : 2^(H n - 1) ≤ n.sqrt := sqrt_lower (Nat.sqrt_pos.mp (by omega))
    have hx := Nat.lt_pow_self (n:=H n-1) (by decide : 1 < 2)
    omega
  have h5 : (groupSize n a b:ℝ)*balanced n a b ≤ 2*n.sqrt := by
    have := group_le_height n hb ha
    exact_mod_cast (show groupSize n a b * balanced n a b ≤ 2*n.sqrt by omega)
  constructor
  · rw [two_mul, Real.rpow_add (by positivity)]
    calc
      _ ≤ (balanced n a b:ℝ)*((4*groupSize n a b)*(H n:ℝ)^β) := by gcongr
      _ = 4*((groupSize n a b:ℝ)*balanced n a b)*(H n:ℝ)^β := by ring
      _ ≤ 4*(2*n.sqrt)*(H n:ℝ)^β := by gcongr
      _ = _ := by ring
  · have h6 := window_bound hs h3
    have h7 : (width n (balanced n a b):ℝ) ≤ 36*n.sqrt*groupSize n a b := by exact_mod_cast h6
    exact h7.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end BSV2.Cost

