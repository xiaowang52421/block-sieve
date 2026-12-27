import BSV2.AppendixLocal

/-!
Spectral prediction. After translation each digit has a centered integer
score in {-1,0,1}. The earlier finite exponential-moment lemma then gives
a uniform tail estimate for each fixed frequency.
-/
namespace BSV2.Appendix
open Finset SparseCount Real
variable {l M : ℕ}

def logSize (M : ℕ) := Nat.clog 2 (2*M)
def radius (M : ℕ) := Nat.sqrt (8*M*logSize M)
def center (l M : ℕ) := if l=2 then M/2 else M
def start (l M : ℕ) := center l M - radius M
def span (M : ℕ) := 2*radius M+2

def level (x : ZMod l) : ℤ := if l=2 then 2*(x.val:ℤ)-1 else (x.val:ℤ)-1

def shifted (k : Plane l M) (i : Fin M) (x : ZMod l) := level (k i+x)

def digitSum (k β : Plane l M) := ∑ i, (k i + β i).val

theorem radius_bound (M : ℕ) : 2*(4*logSize M)*M ≤ (radius M+1)^2 := by
  rw [sq]
  exact (by ring : 2*(4*logSize M)*M=8*M*logSize M).le.trans (Nat.lt_succ_sqrt _).le

theorem logSize_exp (M : ℕ) : 4*(M:ℝ)^3 ≤ exp (↑(4*logSize M:ℕ)) := by
  have h2 : (2:ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  have h3 : (2:ℝ)*M ≤ exp (logSize M) := by
    calc
      _ ≤ (2:ℝ)^logSize M := by
        exact_mod_cast (Nat.le_pow_clog (by decide : 1<2) (2*M))
      _ ≤ (exp 1)^logSize M := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← exp_nat_mul,mul_one]
  have h4 : 4*M^3 ≤ (2*M)^4 := by
    by_cases hm : M=0
    · simp [hm]
    have hi : M^3 ≤ M^4 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [mul_pow]
    omega
  calc
    _ ≤ (2*(M:ℝ))^4 := by exact_mod_cast h4
    _ ≤ (exp (logSize M))^4 := pow_le_pow_left₀ (by positivity) h3 _
    _ = _ := by rw [← exp_nat_mul,Nat.cast_mul]

variable [NeZero l]

theorem level_unit (hl : l=2 ∨ l=3) (x : ZMod l) :
    -1 ≤ level x ∧ level x ≤ 1 := by
  have ht := x.val_lt
  unfold level
  split <;> omega

theorem level_center (hl : l=2 ∨ l=3) : ∑ x : ZMod l, level x = 0 := by
  rw [sum_digits]
  rcases hl with rfl | rfl
  · simp only [sum_range_succ,sum_range_zero,zero_add,level,ZMod.val_natCast]
    decide
  · simp only [sum_range_succ,sum_range_zero,zero_add,level,ZMod.val_natCast]
    decide

theorem shifted_balanced (hl : l=2 ∨ l=3) (k : Plane l M) : Balanced (shifted k) where
  unit := fun _ _ => level_unit hl _
  center := fun i => (Equiv.sum_comp (Equiv.addLeft (k i)) level).trans (level_center hl)

omit [NeZero l] in
theorem shifted_score (k β : Plane l M) :
    score (shifted k) univ β =
      if l=2 then 2*(digitSum k β:ℤ)-M else (digitSum k β:ℤ)-M := by
  by_cases h : l=2
  · simp only [score,shifted,level,h,ite_true,digitSum,Nat.cast_sum,sum_sub_distrib,
      ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  · simp only [score,shifted,level,h,ite_false,digitSum,Nat.cast_sum,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

def outliers (k : Plane l M) :=
  above (shifted k) univ (radius M) ∪ above (fun i x => -shifted k i x) univ (radius M)

theorem regular_shift {k β : Plane l M} (h : β ∉ outliers k) :
    start l M ≤ digitSum k β ∧ digitSum k β ≤ start l M + span M := by
  simp only [outliers,mem_union,above,mem_filter,mem_univ,true_and,score_neg,shifted_score] at h
  unfold start center span
  by_cases hl : l=2
  · simp only [hl,ite_true] at h ⊢
    omega
  · simp only [hl,ite_false] at h ⊢
    omega

theorem one_tail (hM : 0 < M) (w : Fin M → ZMod l → ℤ) (hw : Balanced w) :
    (above w univ (radius M)).card * (4*M^3) ≤ l^M := by
  have h1 : 0 < (univ : Finset (Fin M)).card := by simpa using hM
  have h2 : 2*(4*logSize M)*(univ : Finset (Fin M)).card ≤ (radius M+1)^2 := by
    simpa using radius_bound M
  have hx := exp_tail w hw univ _ _ h1 h2
  have hcard : Fintype.card (Address fun _ : Fin M => ZMod l) = l^M := plane_card .. 
  rw [hcard] at hx
  have hu := (mul_le_mul_of_nonneg_left (logSize_exp M)
    (Nat.cast_nonneg (α:=ℝ) (above w univ (radius M)).card)).trans hx
  exact_mod_cast hu

theorem outliers_le (hl : l=2 ∨ l=3) (hM : 0 < M) (k : Plane l M) :
    (outliers k).card * (2*M^3) ≤ l^M := by
  have h1 := one_tail hM _ (shifted_balanced hl k)
  have h2 := one_tail hM _ (balanced_neg (shifted_balanced hl k))
  have h3 := Nat.mul_le_mul_right (4*M^3) (card_union_le (above (shifted k) univ (radius M))
    (above (fun i x => -shifted k i x) univ (radius M)))
  rw [add_mul] at h3
  have h4 := h3.trans (Nat.add_le_add h1 h2)
  unfold outliers
  rw [mul_left_comm] at h4 ⊢
  omega

end BSV2.Appendix
