import BSV2.Profile
import BSV2.BoundaryBatch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators

/-!
Section 3. Uniform counting on a genuinely dependent product of finite axis
alphabets. The proof uses complete sums; no probability-space independence is
assumed. Scores are integers and all tests on addresses are integral.
-/
namespace BSV2.SparseCount
open Finset Real
variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)]

abbrev Address (I : ι → Type) := (i : ι) → I i

structure Balanced (w : ∀ i, I i → ℤ) : Prop where
  unit : ∀ i x, -1 ≤ w i x ∧ w i x ≤ 1
  center : ∀ i, ∑ x, w i x = 0

def score (w : ∀ i, I i → ℤ) (J : Finset ι) (x : Address I) : ℤ :=
  ∑ i ∈ J, w i (x i)

theorem balanced_neg {w : ∀ i, I i → ℤ} (hw : Balanced w) :
    Balanced (fun i x => -w i x) where
  unit := fun i x => by have := hw.unit i x; omega
  center := fun i => by rw [sum_neg_distrib,hw.center,neg_zero]

omit [∀ i, Fintype (I i)] in
theorem score_neg (w : ∀ i, I i → ℤ) (J : Finset ι) (x : Address I) :
    score (fun i y => -w i y) J x = -score w J x := sum_neg_distrib _

theorem exp_unit (t : ℝ) {z : ℤ} (hz : -1 ≤ z ∧ z ≤ 1) :
    exp (t*z) ≤ exp (t^2/2) + (z:ℝ)*sinh t := by
  have hc := cosh_le_exp_half_sq t
  have hz' : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hz' with rfl | rfl | rfl
  · rw [Int.cast_neg,Int.cast_one,mul_neg_one,← cosh_sub_sinh,neg_one_mul,← sub_eq_add_neg]
    exact sub_le_sub hc le_rfl
  · simp only [Int.cast_zero,mul_zero,exp_zero,zero_mul,add_zero]
    exact Real.one_le_exp (by positivity)
  · rw [Int.cast_one,mul_one,← cosh_add_sinh,one_mul]
    exact add_le_add_left hc _

theorem axis_moment (t : ℝ) {w : ∀ i, I i → ℤ} (hw : Balanced w) (i : ι) :
    ∑ x, exp (t*w i x) ≤ Fintype.card (I i) * exp (t^2/2) := by
  have hs : ∑ x, (w i x : ℝ) = 0 := by exact_mod_cast hw.center i
  calc
    _ ≤ ∑ x, (exp (t^2/2) + (w i x:ℝ) * sinh t) :=
      sum_le_sum fun x _ => exp_unit t (hw.unit i x)
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,hs,zero_mul,add_zero]

variable [DecidableEq ι] [Fintype ι]

noncomputable def term (w : ∀ i, I i → ℤ) (J : Finset ι) (t : ℝ) (i : ι) (x : I i) :=
  if i ∈ J then exp (t*w i x) else 1

omit [∀ i, Fintype (I i)] in
theorem factor_identity (w : ∀ i, I i → ℤ) (J : Finset ι) (t : ℝ) (x : Address I) :
    exp (t*score w J x) = ∏ i, term w J t i (x i) := by
  simp only [score,Int.cast_sum,mul_sum,exp_sum,term,prod_ite_mem,univ_inter]

omit [Fintype ι] in
theorem term_sum (w : ∀ i, I i → ℤ) (hw : Balanced w) (J : Finset ι) (t : ℝ) (i : ι) :
    ∑ x, term w J t i x ≤
      Fintype.card (I i) * (if i ∈ J then exp (t^2/2) else 1) := by
  by_cases h : i ∈ J
  · simpa only [term,ite_eq_left h] using axis_moment t hw i
  · simp [term,h]

theorem exponential_sum (w : ∀ i, I i → ℤ) (hw : Balanced w) (J : Finset ι) (t : ℝ) :
    (∑ x : Address I, exp (t*score w J x)) ≤
      (Fintype.card (Address I):ℝ) * exp ((J.card:ℝ)*(t^2/2)) := by
  simp_rw [factor_identity]
  rw [← Fintype.prod_sum (term w J t)]
  calc
    _ ≤ ∏ i, ((Fintype.card (I i):ℝ) * (if i ∈ J then exp (t^2/2) else 1)) := by
      refine prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => ?_) (fun i _ => term_sum w hw J t i)
      unfold term
      split <;> positivity
    _ = _ := by
      rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,← exp_nat_mul,
          Fintype.card_pi,Nat.cast_prod]

/-- Positive tail with a strict integral threshold u. -/
def above (w : ∀ i, I i → ℤ) (J : Finset ι) (u : ℕ) :=
  (univ : Finset (Address I)).filter fun x => (u:ℤ) < score w J x

theorem tilted (w : ∀ i, I i → ℤ) (hw : Balanced w) (J : Finset ι)
    (u : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((above w J u).card:ℝ) * exp (t*((u:ℝ)+1)) ≤
      (Fintype.card (Address I):ℝ) * exp ((J.card:ℝ)*(t^2/2)) := by
  calc
    _ = ∑ _x ∈ above w J u, exp (t*((u:ℝ)+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ above w J u, exp (t*score w J x) := by
      refine sum_le_sum fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
      have hs : (u:ℤ)+1 ≤ score w J x := (mem_filter.mp hx).2
      exact_mod_cast hs
    _ ≤ ∑ x : Address I, exp (t*score w J x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := exponential_sum w hw J t

omit [∀ i, Fintype (I i)] [DecidableEq ι] [Fintype ι] in
theorem tilt_arithmetic {d u L : ℕ} (hd : 0 < d) (hsep : 2*L*d ≤ (u+1)^2) :
    (L:ℝ) + (d:ℝ)*((((u:ℝ)+1)/d)^2/2) ≤ (((u:ℝ)+1)/d)*((u:ℝ)+1) := by
  have hd' : (0:ℝ) < d := by positivity
  have h : (2:ℝ)*L*d ≤ ((u:ℝ)+1)^2 := by exact_mod_cast hsep
  have hi : (L:ℝ) ≤ ((u:ℝ)+1)^2/(2*d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  refine (add_le_add_left hi _).trans_eq ?_
  field_simp
  ring

theorem exp_tail (w : ∀ i, I i → ℤ) (hw : Balanced w) (J : Finset ι)
    (u L : ℕ) (hd : 0 < J.card) (hsep : 2*L*J.card ≤ (u+1)^2) :
    ((above w J u).card:ℝ)*exp L ≤ Fintype.card (Address I) := by
  let t := ((u:ℝ)+1)/J.card
  have ht : 0 ≤ t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ (exp_pos ((J.card:ℝ)*(t^2/2)))
  rw [mul_assoc,← exp_add]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (tilt_arithmetic hd hsep))
    (Nat.cast_nonneg _)).trans (tilted w hw J u ht)

def line (ell d : ℕ) := (64^2*d*ell).sqrt

def hits (w : ∀ i, I i → ℤ) (J : Finset ι) (ell : ℕ) :=
  above w J (line ell J.card)

theorem line_sep (ell d : ℕ) : 2*(2048*ell)*d ≤ (line ell d + 1)^2 := by
  have h := Nat.lt_succ_sqrt (64^2*d*ell)
  rw [sq]
  exact le_trans (by ring : 2*(2048*ell)*d = 64^2*d*ell).le h.le

theorem height_exp {H ell : ℕ} (hH : H ≤ 2^ell) :
    (H:ℝ)^500 ≤ exp (↑(2048*ell:ℕ)) := by
  have h2 : (2:ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using (add_one_le_exp 1)
  have hH' : (H:ℝ) ≤ exp ell := by
    calc
      _ ≤ (2:ℝ)^ell := by exact_mod_cast hH
      _ ≤ (exp 1)^ell := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← exp_nat_mul,mul_one]
  calc
    _ ≤ (exp ell)^500 := pow_le_pow_left₀ (by positivity) hH' _
    _ = exp ((500:ℝ)*ell) := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) ell)])

theorem hits_small {H ell : ℕ} (hH : H ≤ 2^ell) (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (J : Finset ι) (hd : 0 < J.card) :
    (hits w J ell).card * H^500 ≤ Fintype.card (Address I) := by
  have hsum := exp_tail w hw J (line ell J.card) (2048*ell) hd (line_sep ..)
  have hx : ((hits w J ell).card:ℝ) * (H:ℝ)^500 ≤ Fintype.card (Address I) :=
    (mul_le_mul_of_nonneg_left (height_exp hH) (Nat.cast_nonneg _)).trans hsum
  exact_mod_cast hx

end BSV2.SparseCount
