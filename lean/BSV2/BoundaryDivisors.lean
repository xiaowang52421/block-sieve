import BSV2.BoundaryBasic

/-!
Explicit boundary estimates, Part II. Pointwise divisor moment estimate.
The local harmonic inequality is imported from the checked Std-only file.
Here its numerator and denominator are related to an actual harmonic sum.
-/

namespace BSV2.Boundary
open Finset
open BlockSieve.DivisorCounts

variable {v m n d : ℕ}

theorem tau_pos (hv : 0 < v) : 0 < tau v :=
  card_pos.mpr (Nat.nonempty_divisors.mpr hv.ne')

theorem tau_one : tau 1 = 1 := by simp [tau]

theorem tau_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) : tau (p^k) = k+1 := by
  simp [tau, Nat.divisors_prime_pow hp]

theorem tau_mul {a b : ℕ} (h : a.Coprime b) : tau (a*b) = tau a * tau b :=
  h.card_divisors_mul

theorem tau_submultiplicative (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [← card_product]
  let combine : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  refine le_trans (card_le_card ?_) (card_image_le (s:=a.divisors ×ˢ b.divisors) (f:=combine))
  intro x hx
  obtain ⟨hdiv, hpos⟩ := Nat.mem_divisors.mp hx
  obtain ⟨s, t, hs, ht, he⟩ := Nat.dvd_mul.mp hdiv
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hpos
  exact mem_image.mpr ⟨(s,t), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hs,ha⟩,
    Nat.mem_divisors.mpr ⟨ht,hb⟩⟩, he⟩

/-- Actual divisors in the small half of the hyperbola. -/
def small (m v : ℕ) : Finset ℕ := v.divisors.filter (· ≤ m)

theorem small_subset (m v : ℕ) : small m v ⊆ v.divisors := filter_subset _ _

theorem small_iff : d ∈ small m v ↔ d ∈ v.divisors ∧ d ≤ m := mem_filter

theorem small_eq (m : ℕ) (hv : 0 < v) :
    small m v = (Icc 1 m).filter (· ∣ v) := by
  ext x
  rw [small_iff, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hx,hxm⟩
    exact ⟨⟨Nat.pos_of_mem_divisors hx,hxm⟩,Nat.dvd_of_mem_divisors hx⟩
  · rintro ⟨⟨_,hxm⟩,hdiv⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hdiv,hv.ne'⟩,hxm⟩

theorem small_half (hv : v < (m+1)*(m+1)) : tau v ≤ 2*(small m v).card := by
  have h : v.divisors ⊆ small m v ∪ (small m v).image (v / ·) := by
    intro x hx
    by_cases hxm : x ≤ m
    · exact mem_union_left _ (small_iff.mpr ⟨hx,hxm⟩)
    · obtain ⟨hdiv,hne⟩ := Nat.mem_divisors.mp hx
      have he : v/x ≤ m := by
        by_contra! hlarge
        have hle := Nat.mul_le_mul (show m+1 ≤ x by omega) hlarge
        rw [Nat.mul_div_cancel' hdiv] at hle
        exact hv.not_ge hle
      have hmem : v/x ∈ small m v :=
        small_iff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv,hne⟩,he⟩
      exact mem_union_right _ (mem_image.mpr ⟨v/x,hmem,Nat.div_div_self hdiv hne⟩)
  unfold tau
  exact le_trans (card_le_card h) ((card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _))

theorem harmonic_range (k : ℕ) :
    harmonic k = ∑ i ∈ range k, 1 / ((i:ℝ)+1) := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    unfold harmonic at *
    rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]
    push_cast
    rfl

theorem harmonic_fac (k : ℕ) :
    harmonic k * (fac k : ℝ) = numer k := by
  induction k with
  | zero => simp [harmonic, numer]
  | succ k ih =>
    have hp : (0:ℝ) < k+1 := by positivity
    have hstep : harmonic (k+1) = harmonic k + 1/((k:ℝ)+1) := by
      rw [harmonic_range, harmonic_range k, sum_range_succ]
    rw [hstep, fac, numer]
    push_cast
    rw [← ih]
    field_simp

theorem harmonic_bound_fifth (k : ℕ) : (harmonic k)^5 ≤ (k:ℝ)^3 := by
  have hpositive : 0 < (fac k : ℝ) := by exact_mod_cast fac_pos k
  apply le_of_mul_le_mul_right _ (pow_pos hpositive 5)
  rw [← mul_pow, harmonic_fac]
  exact_mod_cast harmonic_fifth k

/-- Reciprocals of tau, including 0 at zero. -/
noncomputable def invTau : ArithmeticFunction ℝ :=
  ⟨fun x => 1 / (tau x : ℝ), by simp [tau]⟩

theorem invTau_mult : invTau.IsMultiplicative := by
  constructor
  · change 1 / (tau 1 : ℝ) = 1
    simp [tau_one]
  · intro a b h
    change 1 / (tau (a*b) : ℝ) = (1/(tau a:ℝ))*(1/(tau b:ℝ))
    simp [tau_mul h, mul_comm]

noncomputable def inverseMass (x : ℕ) : ℝ := ∑ d ∈ x.divisors, 1 / (tau d : ℝ)

theorem inverseMass_nonneg (x : ℕ) : 0 ≤ inverseMass x :=
  sum_nonneg fun _ _ => by positivity

theorem inverseMass_pos (hv : 0 < v) : 0 < inverseMass v := by
  refine sum_pos' (fun _ _ => by positivity) ⟨1,Nat.one_mem_divisors.mpr hv.ne',?_⟩
  norm_num [tau]

theorem inverseMass_mul {a b : ℕ} (h : a.Coprime b) :
    inverseMass (a*b) = inverseMass a * inverseMass b := by
  have hi : (invTau * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    invTau_mult.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R:=ℝ))
  have ht := hi.map_mul_of_coprime h
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at ht
  exact ht

theorem inverseMass_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    inverseMass (p^k) = harmonic (k+1) := by
  unfold inverseMass
  rw [Nat.sum_divisors_prime_pow hp, harmonic_range]
  exact sum_congr rfl fun i _ => by simp [tau_prime_power hp]

theorem inverseMass_fifth (v : ℕ) : (inverseMass v)^5 ≤ (tau v : ℝ)^3 := by
  induction v using Nat.recOnPrimeCoprime with
  | zero => simp [inverseMass, tau]
  | prime_pow p k hp =>
    rw [inverseMass_prime_power hp, tau_prime_power hp]
    exact harmonic_bound_fifth (k+1)
  | coprime a b _ _ hp ha hb =>
    rw [inverseMass_mul hp, tau_mul hp, Nat.cast_mul, mul_pow, mul_pow]
    exact mul_le_mul ha hb (pow_nonneg (inverseMass_nonneg b) _) (by positivity)

/-- A direct fifth-power Young inequality. This only uses the ordered real ring. -/
private theorem fifth_young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    5 * x * y^4 ≤ x^5 + 4 * y^5 := by
  have h := mul_nonneg (sq_nonneg (x-y))
    (show 0 ≤ x^3 + 2*x^2*y + 3*x*y^2 + 4*y^3 by positivity)
  nlinarith only [h]

private theorem holder_term (a k : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) {x : ℝ}
    (hx : 0 < x) : 5 * a * k^4 ≤ a^5 * x^4 + 4 * k^5 * (1/x) := by
  have hy := fifth_young (mul_nonneg ha hx.le) hk
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul, mul_assoc (4*k^5), one_div, inv_mul_cancel₀ hx.ne', mul_one]
  nlinarith only [hy]

/-- One side of Hölder on actual divisors, using the whole divisor sum in the denominator. -/
theorem small_holder (m : ℕ) (hv : 0 < v) :
    ((small m v).card : ℝ)^5 ≤ (inverseMass v)^4 *
        (∑ d ∈ small m v, (tau d : ℝ)^4) := by
  let a := inverseMass v
  let k : ℝ := (small m v).card
  have ha : 0 < a := inverseMass_pos hv
  have hk : 0 ≤ k := by unfold k; positivity
  have ht : (∑ _d ∈ small m v, 5 * a * k^4) ≤
      ∑ d ∈ small m v, (a^5 * (tau d : ℝ)^4 + 4 * k^5 * (1/(tau d:ℝ))) := by
    refine sum_le_sum fun d hd => holder_term a k ha.le hk ?_
    exact_mod_cast tau_pos (Nat.pos_of_mem_divisors (small_subset _ _ hd))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  have hm : (∑ d ∈ small m v, 1 / (tau d:ℝ)) ≤ a :=
    sum_le_sum_of_subset_of_nonneg (small_subset m v) (by intros; positivity)
  have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * k^5 by positivity)
  change k^5 ≤ a^4 * _
  apply le_of_mul_le_mul_left _ ha
  change k * (5*a*k^4) ≤ _ at ht
  nlinarith only [ht, hu]

theorem small_moment_fifth (hv : v < (m+1)*(m+1)) :
    (tau v : ℝ)^13 ≤ (32*(∑ d ∈ small m v, (tau d:ℝ)^4))^5 := by
  by_cases hv0 : v = 0
  · simp [hv0, tau, small]
  let D : ℝ := tau v
  let M := ∑ d ∈ small m v, (tau d:ℝ)^4
  have hD : 0 < D := by unfold D; exact_mod_cast tau_pos (Nat.pos_of_ne_zero hv0)
  have hM : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have hsize : D ≤ 2*((small m v).card:ℝ) := by unfold D; exact_mod_cast small_half hv
  have h1 : D^5 ≤ 32*M * (inverseMass v)^4 := by
    calc
      _ ≤ (2*((small m v).card:ℝ))^5 := pow_le_pow_left₀ hD.le hsize _
      _ = 32*((small m v).card:ℝ)^5 := by ring
      _ ≤ 32*((inverseMass v)^4*M) := by
        exact mul_le_mul_of_nonneg_left (small_holder m (Nat.pos_of_ne_zero hv0)) (by norm_num)
      _ = _ := by ring
  change D^13 ≤ (32*M)^5
  apply le_of_mul_le_mul_right _ (pow_pos hD 12)
  calc
    _ = (D^5)^5 := by ring
    _ ≤ (32*M * (inverseMass v)^4)^5 := pow_le_pow_left₀ (by positivity) h1 _
    _ = (32*M)^5 * ((inverseMass v)^5)^4 := by ring
    _ ≤ (32*M)^5 * (D^3)^4 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg (inverseMass_nonneg v) _) (inverseMass_fifth v) 4)
        (by positivity)
    _ = _ := by ring

/-- Pointwise form of the fractional moment inequality (6.1). -/
theorem small_moment (hv : v < (m+1)*(m+1)) :
    (tau v : ℝ)^((13:ℝ)/5) ≤ 32*(∑ d ∈ small m v, (tau d:ℝ)^4) := by
  apply (pow_le_pow_iff_left₀ (by positivity)
    (show 0 ≤ 32 * ∑ d ∈ small m v, (tau d:ℝ)^4 from
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity))
    (by decide : (5:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (13:ℝ)/5 * ↑(5:ℕ) = ↑(13:ℕ) by norm_num,
      Real.rpow_natCast]
  exact small_moment_fifth hv

end BSV2.Boundary
