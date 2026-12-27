import BSV2.RadixDigit

/-! A table for reduction modulo b in every digit of a short word.
The recurrence needs a single earlier entry. -/
namespace BSV2.Radix
variable {R b i j x y W : ℕ}

def trim (R b x : ℕ) : ℕ :=
  if _h : 1 < R ∧ 0 < x then x%R%b + R*trim R b (x/R) else 0
termination_by x
decreasing_by exact Nat.div_lt_self _h.2 _h.1

theorem trim_zero (R b : ℕ) : trim R b 0 = 0 := by rw [trim]; simp

theorem trim_eq (hr : 1 < R) (x b : ℕ) :
    trim R b x = x%R%b + R*trim R b (x/R) := by
  by_cases hx : 0 < x
  · rw [trim,dite_eq_left ⟨hr,hx⟩]
  · rw [Nat.eq_zero_of_not_pos hx,Nat.zero_div,trim_zero]; simp

theorem trim_le (hr : 1 < R) (b x : ℕ) : trim R b x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hh
    · exact (trim_zero _ _).le
    rw [trim_eq hr]
    exact (Nat.add_le_add (Nat.mod_le ..)
      (Nat.mul_le_mul_left R (ih (x/R) (Nat.div_lt_self hh hr)))).trans_eq (Nat.mod_add_div ..)

theorem trim_digit (hr : 1 < R) (b x i : ℕ) :
    atDigit R (trim R b x) i = atDigit R x i % b := by
  induction i generalizing x with
  | zero =>
    rw [at_zero,trim_eq hr,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt (Nat.mod_lt _ (by omega))),at_zero]
  | succ i ih =>
    rw [at_succ,trim_eq hr,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ((Nat.mod_le ..).trans_lt (Nat.mod_lt _ (by omega))),
      Nat.zero_add,ih,← at_succ]

theorem trim_small (hr : 1 < R) (hb : 0 < b) (x : ℕ) : Small b R (trim R b x) :=
  fun i => by rw [trim_digit hr]; exact Nat.mod_lt _ hb

def Clean (R b W x : ℕ) := x < R^W ∧ Small b R x

theorem Clean.zero (hr : 0 < R) (hb : 0 < b) (W : ℕ) : Clean R b W 0 :=
  ⟨pow_pos hr W,fun _ => by rw [digit_zero]; exact hb⟩

theorem Clean.right (h : Clean R b W x) (j : ℕ) : Clean R b W (x/R^j) :=
  ⟨(Nat.div_le_self ..).trans_lt h.1,h.2.right j⟩

theorem Clean.add_lt (hx : Clean R b W x) (hy : Clean R b W y)
    (hb : 2*b ≤ R) : x+y < R^W := by
  have hr : 1 < R := by have := hx.2 0; omega
  have h1 := hx.1
  have h2 := hy.1
  apply bound_next (by omega : 0<R)
  · rw [pow_succ']
    exact lt_of_lt_of_le (show x+y < 2*R^W by omega) (Nat.mul_le_mul_right _ hr)
  · rw [hx.2.sum hy.2 hb,digit_out h1 (by omega) le_rfl,digit_out h2 (by omega) le_rfl]

theorem Clean.merge (hx : Clean R b W x) (hy : Clean R b W y)
    (hb : 2*b ≤ R) : Clean R b W (trim R b (x+y)) := by
  have := hx.2 0
  have hr : 1 < R := by omega
  exact ⟨(trim_le hr _ _).trans_lt (hx.add_lt hy hb),trim_small hr (by omega) _⟩

theorem Clean.value (hx : Clean R b W x) (hy : Clean R b W y)
    (hb : 2*b ≤ R) (i : ℕ) :
    (atDigit R (trim R b (x+y)) i : ZMod b) =
      (atDigit R x i : ZMod b) + (atDigit R y i : ZMod b) := by
  have := hx.2 0
  rw [trim_digit (by omega),hx.2.sum hy.2 hb,ZMod.natCast_mod,Nat.cast_add]

end BSV2.Radix
