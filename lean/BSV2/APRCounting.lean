import BSV2.APRWeights
import BSV2.Scales

/-! Double counting. Each progression contributes its modulus d for each
prime hit. At fixed k these primes inject into the actual candidate set
for kW, with each contribution at most X/k. -/
namespace BSV2.Primes
open Finset Real Supply
noncomputable section
variable {d W k X B : ℕ}

def Hit (X d k : ℕ) : Prop := (k*d+1).Prime ∧ k*d+1 ≤ X

instance (X d k : ℕ) : Decidable (Hit X d k) := by unfold Hit; infer_instance

def rows (d X : ℕ) := (Icc 1 X).filter (Hit X d)
def col (W k X : ℕ) := W.divisors.filter fun d => Hit X d k

theorem class_divisor {q : ℕ} (hq : q ∈ inClass d X) :
    d ∣ q-1 := by
  have h := (mem_filter.mp hq).2
  apply (Nat.modEq_iff_dvd' h.1.one_le).mp
  apply (ZMod.natCast_eq_natCast_iff 1 q d).mp
  rw [Nat.cast_one,h.2]

theorem class_inj :
    (inClass d X).card ≤ (rows d X).card := by
  apply card_le_card_of_injOn (fun q => (q-1)/d)
  · intro q hq
    have hp := (mem_filter.mp hq).2.1
    have hl := (mem_Icc.mp (mem_filter.mp hq).1).2
    have he := Nat.div_mul_cancel (class_divisor hq)
    have h1 := hp.one_lt
    have hk : 1 ≤ (q-1)/d := by
      by_contra! hc
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc),zero_mul] at he
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,(Nat.div_le_self ..).trans (by omega)⟩,?_⟩
    unfold Hit
    rwa [he,Nat.sub_add_cancel hp.one_le,and_iff_right hp]
  · intro q hq r hr he
    have h := congrArg (· * d) he
    change (q-1)/d*d = (r-1)/d*d at h
    rw [Nat.div_mul_cancel (class_divisor hq),Nat.div_mul_cancel (class_divisor hr)] at h
    have := (mem_filter.mp hq).2.1.one_le
    have := (mem_filter.mp hr).2.1.one_le
    omega

theorem col_inj (hk : 0 < k) :
    (col W k X).card ≤ (candidates (k*W)).card := by
  apply card_le_card_of_injOn (fun d => k*d+1)
  · intro d hd
    obtain ⟨hd', hp, _⟩ := mem_filter.mp hd
    have hm := Nat.mul_le_mul_left k (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_divisors.mp hd').2) (Nat.dvd_of_mem_divisors hd'))
    exact mem_filter.mpr ⟨mem_range.mpr (by change k*d+1 < k*W+2; omega),hp,by
      rw [Nat.add_sub_cancel]
      exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd')⟩
  · intro d _ e _ he
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel he)

theorem col_weight (hk : 0 < k) (hc : (candidates (k*W)).card ≤ B) :
    (∑ d ∈ col W k X, (d:ℝ)) ≤ ((B:ℝ)*X) * (1/k) := by
  calc
    _ ≤ ∑ _d ∈ col W k X, (X:ℝ) / k := by
      refine sum_le_sum (fun d hd => (le_div_iff₀ (by positivity)).mpr ?_)
      have ht := (mem_filter.mp hd).2.2
      rw [mul_comm]
      exact_mod_cast (show k*d ≤ X by omega)
    _ ≤ (B:ℝ) * (X/k:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((col_inj hk).trans hc)) (by positivity)
    _ = _ := by ring

theorem mass_upper (h : ∀ k ∈ Icc 1 X, (candidates (k*W)).card ≤ B) :
    (∑ d ∈ W.divisors, score d X) ≤ ((B:ℝ)*X) * Boundary.harmonic X := by
  calc
    _ ≤ ∑ d ∈ W.divisors, ∑ _k ∈ rows d X, (d:ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [sum_const,nsmul_eq_mul,score,mul_comm (d:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr class_inj) (by positivity)
    _ = ∑ k ∈ Icc 1 X, ∑ d ∈ col W k X, (d:ℝ) := by
      simp only [col,rows,sum_filter]
      rw [sum_comm]
    _ ≤ _ := by
      rw [Boundary.harmonic,mul_sum]
      exact sum_le_sum fun k hk => col_weight (mem_Icc.mp hk).1 (h k hk)

def PairRich (W X : ℕ) : Prop :=
  ∀ d r : ℕ, d*r = W → (X:ℝ) ≤ 4 * log X * (score d X + score r X)

theorem mass_lower (hr : PairRich W X) :
    (W.divisors.card:ℝ) * X ≤ 8 * log X * ∑ d ∈ W.divisors, score d X := by
  have h := sum_le_sum (s:=W.divisors) fun d hd =>
    hr d (W/d) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    Nat.sum_div_divisors W (fun d => score d X)] at h
  linarith only [h]

theorem product_lower (L : ℕ) : 2^(candidates L).card ≤ allPrimes L := by
  rw [← prod_const]
  exact prod_le_prod fun q hq => (mem_filter.mp hq).2.1.two_le

theorem many_primes {h : ℕ} (hX : X = 2^h) (hr : PairRich W X)
    (hc : 8*h*B*(h+1) < W.divisors.card) :
    ∃ k ∈ Icc 1 X, 2^B < allPrimes (k*W) := by
  by_contra! hall
  have ht : ∀ k ∈ Icc 1 X, (candidates (k*W)).card ≤ B := by
    intro k hk
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      ((product_lower _).trans (hall k hk))
  have hx : 1 ≤ X := hX ▸ (Nat.one_le_pow h 2 (by decide))
  have h1 := mass_lower hr
  have h2 := mass_upper ht
  have h3 := Boundary.harmonic_le_of_lt_pow
    (show X < 2^(h+1) by rw [hX]; exact pow_lt_pow_right₀ (by decide) (by omega))
  have h4 : log X ≤ (h:ℝ) := by
    rw [hX,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    simpa using mul_le_mul_of_nonneg_left ln_two_upper (Nat.cast_nonneg (α:=ℝ) h)
  have h5 : (0:ℝ) ≤ log X := log_nonneg (Nat.one_le_cast.mpr hx)
  have hm : (0:ℝ) ≤ ∑ d ∈ W.divisors, score d X := sum_nonneg fun d _ => score_nonneg ..
  have hub : (W.divisors.card:ℝ)*X ≤ (↑(8*h*B*(h+1):ℕ):ℝ)*X := by
    refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) (h2.trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))) hm (by positivity)).trans ?_)
    push_cast
    exact le_of_eq (by ring)
  have ha := le_of_mul_le_mul_right hub (by positivity : (0:ℝ) < X)
  exact hc.not_ge (Nat.cast_le.mp ha)

end
end BSV2.Primes
