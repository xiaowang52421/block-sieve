import BSV2.RAMShort

/-! Natural-number radix arithmetic. The digit index is zero based.
All statements are independent of machine operations. -/
namespace BSV2.Radix
variable {R b i j x y : ℕ}

def atDigit (R x i : ℕ) := x/R^i%R

theorem at_zero (R x : ℕ) : atDigit R x 0 = x%R := by simp [atDigit]
theorem digit_zero (R i : ℕ) : atDigit R 0 i = 0 := by simp [atDigit]

theorem at_div (R x j i : ℕ) : atDigit R (x/R^j) i = atDigit R x (j+i) := by
  rw [atDigit,atDigit,Nat.div_div_eq_div_mul,pow_add]

theorem at_succ (R x i : ℕ) : atDigit R x (i+1) = atDigit R (x/R) i := by
  rw [Nat.add_comm,← at_div,pow_one]

theorem at_mod (x : ℕ) (h : i < j) : atDigit R (x%R^j) i = atDigit R x i := by
  have he : R^j = R^i*R^(j-i) := by rw [← pow_add,Nat.add_sub_of_le h.le]
  rw [atDigit,atDigit,he,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

theorem at_mul (x : ℕ) (h : 0<R) (hj : j ≤ i) :
    atDigit R (x*R^j) i = atDigit R x (i-j) := by
  have hx := at_div R (x*R^j) j (i-j)
  rw [Nat.mul_div_cancel x (pow_pos h _),Nat.add_sub_of_le hj] at hx
  exact hx.symm

theorem at_mul_low (x : ℕ) (hj : i < j) :
    atDigit R (x*R^j) i = 0 := by
  rw [← at_mod _ hj,Nat.mul_mod_left,digit_zero]

theorem digit_out (hx : x < R^j) (hR : 0<R) (hi : j ≤ i) : atDigit R x i = 0 := by
  rw [atDigit,Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right hR hi)),Nat.zero_mod]

theorem sum_low (h : x%R+y%R < R) (hr : 0<R) :
    (x+y)/R = x/R+y/R ∧ (x+y)%R = x%R+y%R := by
  apply (Nat.div_mod_unique hr).mpr
  rw [Nat.mul_add]
  have := Nat.mod_add_div x R
  have := Nat.mod_add_div y R
  omega

def Small (b R x : ℕ) : Prop := ∀ i, atDigit R x i < b

theorem Small.right (hx : Small b R x) (j : ℕ) : Small b R (x/R^j) :=
  fun i => by rw [at_div]; exact hx _

theorem Small.tail (hx : Small b R x) : Small b R (x/R) := by
  simpa only [pow_one] using hx.right 1

theorem Small.sum (hx : Small b R x) (hy : Small b R y) (h : 2*b ≤ R) (i : ℕ) :
    atDigit R (x+y) i = atDigit R x i + atDigit R y i := by
  induction i generalizing x y with
  | zero =>
    have h₁ := hx 0
    have h₂ := hy 0
    rw [at_zero] at h₁ h₂
    rw [at_zero,at_zero,at_zero]
    exact (sum_low (by omega) (by omega)).2
  | succ i ih =>
    have h₁ := hx 0
    have h₂ := hy 0
    rw [at_zero] at h₁ h₂
    rw [at_succ,at_succ R x,at_succ R y,(sum_low (R:=R) (x:=x) (y:=y) (by omega) (by omega)).1]
    exact ih hx.tail hy.tail

theorem bound_next (hr : 0<R) (hx : x < R^(i+1)) (h : atDigit R x i = 0) :
    x < R^i := by
  rw [pow_succ'] at hx
  have ht := (Nat.div_lt_iff_lt_mul (pow_pos hr i)).mpr hx
  rw [atDigit,Nat.mod_eq_of_lt ht] at h
  exact (Nat.div_eq_zero_iff_lt (pow_pos hr _)).mp h

end BSV2.Radix
