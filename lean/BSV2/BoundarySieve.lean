import BSV2.BoundaryExceptions

/-!
Explicit boundary estimates, Part IV. Prime reciprocal sums, sieve loops, and
the cost of generating the factorizations. The only prime estimate used here
is the standard integer bound primorial k ≤ 4^k, also proved in Mathlib.
-/

namespace BSV2.Boundary

open Finset
variable {n m W H ell v : ℕ}

def primeBand (j : ℕ) : Finset ℕ := (Ico (2^j) (2^(j+1))).filter Nat.Prime

theorem primeBand_card (j : ℕ) : j * (primeBand j).card ≤ 4 * 2^j := by
  have hs : primeBand j ⊆ (2^(j+1)).primesLE := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hi).2.le,hp'⟩
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp
  calc
    _ = ∏ _p ∈ primeBand j, 2^j := by rw [prod_const,pow_mul]
    _ ≤ ∏ p ∈ primeBand j, p := by
      exact prod_le_prod fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
    _ ≤ ∏ p ∈ Nat.primesLE (2^(j+1)), p := by
      exact prod_le_prod_of_subset_of_one_le hs fun p hp _ => (Nat.mem_primesLE.mp hp).2.pos
    _ = primorial (2^(j+1)) := (primorial_eq_prod_primesLE _).symm
    _ ≤ 4^(2^(j+1)) := primorial_le_four_pow _
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
      congr 1
      ring

theorem primeBand_sum {j : ℕ} (hj : 0 < j) :
    ∑ p ∈ primeBand j, 1 / (p:ℝ) ≤ 4 / (j:ℝ) := by
  let t := 2^j
  have ht : 0 < (t:ℝ) := by unfold t; positivity
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  calc
    _ ≤ ∑ _p ∈ primeBand j, 1 / (t:ℝ) := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le ht ?_
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
    _ = ((primeBand j).card:ℝ) / t := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ ht hj', mul_comm]
      exact_mod_cast primeBand_card j

theorem prime_dyadic_sum (j : ℕ) :
    (∑ p ∈ Ico 1 ((2:ℕ)^(j+1)) with p.Prime, 1 / (p:ℝ)) ≤ 4 * harmonic j := by
  induction j with
  | zero =>
    have hempty : (Ico 1 2).filter Nat.Prime = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have he := (mem_Ico.mp (mem_filter.mp hx).1).2
      have hl := (mem_filter.mp hx).2.two_le
      omega
    rw [show (2:ℕ)^(0+1) = 2 by decide, hempty]
    simp [harmonic]
  | succ j ih =>
    have hm : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
    have hh : (2:ℕ)^(j+1) ≤ 2^(j+1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : harmonic (j+1) = harmonic j + 1 / ((j+1:ℕ):ℝ) := by
      unfold harmonic
      rw [sum_Icc_succ_top (by omega)]
    rw [sum_filter, ← sum_Ico_consecutive _ hm hh, ← sum_filter, ← sum_filter,
        he, mul_add]
    rw [mul_one_div]
    exact add_le_add ih (primeBand_sum (Nat.succ_pos j))

/-- No appeal to asymptotic prime distribution is needed for the sieve. -/
theorem prime_recip_sum_le (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1) :
    (∑ p ∈ m.primesLE, 1 / (p:ℝ)) ≤ 4 * (ell:ℝ) := by
  have hlt : m < 2^(H+1) := (power_height hH).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hs : m.primesLE ⊆ (Ico 1 (2^(H+1))).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpm,hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp'.pos,hpm.trans_lt hlt⟩,hp'⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
    ((prime_dyadic_sum H).trans (mul_le_mul_of_nonneg_left
      (harmonic_le_of_lt_pow (log_height hell)) (by norm_num)))

/-- Geometric sum over all powers, including the first power. -/
private theorem prime_power_sum_aux {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ((p:ℝ)-1) * (∑ a ∈ Icc 1 k, 1 / ((p^a:ℕ):ℝ)) =
      1 - 1 / ((p:ℝ)^k) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.cast_pow, pow_succ]
    field_simp
    ring

theorem prime_power_sum_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (∑ a ∈ Icc 1 k, 1 / ((p^a:ℕ):ℝ)) ≤ 2 * (1 / (p:ℝ)) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p-1 by linarith)
  rw [prime_power_sum_aux (by omega : 0 < p)]
  refine le_trans (sub_le_self _ (by positivity)) ?_
  have hp0 : (0:ℝ) < p := by linarith
  field_simp
  linarith

theorem all_prime_power_sum_le (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (k : ℕ) :
    (∑ p ∈ m.primesLE, ∑ a ∈ Icc 1 k, 1 / ((p^a:ℕ):ℝ)) ≤ 8 * (ell:ℝ) := by
  calc
    _ ≤ ∑ p ∈ m.primesLE, 2 * (1 / (p:ℝ)) :=
      sum_le_sum fun _ hp => prime_power_sum_le (Nat.mem_primesLE.mp hp).2.two_le k
    _ ≤ _ := by rw [← mul_sum]; linarith [prime_recip_sum_le hH hell]

theorem prime_count_le (m : ℕ) : m.primesLE.card ≤ m := by
  have hs : m.primesLE ⊆ Icc 1 m := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hp'.pos,h⟩
  simpa [Nat.card_Icc] using card_le_card hs

/-- Nonempty power rows. Entries larger than n are not scheduled. -/
def powerPairs (n m H : ℕ) : Finset (ℕ × ℕ) :=
  (m.primesLE ×ˢ Icc 1 (2*H)).filter (fun pa => pa.1 ^ pa.2 ≤ n)

/-- Count visits to both intervals separately. This upper bound even permits overlap. -/
def rawVisitsAt (n m W d : ℕ) : ℕ :=
  ((Ioc (n-W) n).filter (d ∣ ·)).card + ((Icc 1 m).filter (d ∣ ·)).card

def sieveVisits (n m W H : ℕ) : ℕ :=
  ∑ pa ∈ powerPairs n m H, rawVisitsAt n m W (pa.1 ^ pa.2)

/-- Pre-sieving by the loop over all positive multiples of each prime. -/
def initialMarks (m : ℕ) : ℕ := ∑ p ∈ m.primesLE, m/p

def sieveWork (n m W H : ℕ) : ℕ :=
  m + initialMarks m + m.primesLE.card + (powerPairs n m H).card +
    sieveVisits n m W H + (V n m W).card

theorem product_height (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) : n < 2^(2*H) := by
  have h1 : n < (m+1)*(m+1) := by rw [hm]; exact Nat.lt_succ_sqrt n
  have h2 : m+1 ≤ 2^H := power_height hH
  have h3 := Nat.mul_le_mul h2 h2
  rw [two_mul, pow_add]
  exact h1.trans_le h3

theorem mem_powerPairs {p a : ℕ} (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) :
    (p,a) ∈ powerPairs n m H ↔ p ≤ m ∧ p.Prime ∧ 0 < a ∧ p^a ≤ n := by
  simp only [powerPairs,mem_filter,mem_product,Nat.mem_primesLE,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp,hprime⟩,ha,_⟩,hl⟩
    exact ⟨hp,hprime,ha,hl⟩
  · rintro ⟨hp,hprime,ha,hl⟩
    have hq := (Nat.pow_le_pow_left hprime.two_le a).trans (hl.trans (product_height hm hH).le)
    have hk := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp hq
    exact ⟨⟨⟨hp,hprime⟩,ha,hk⟩,hl⟩

theorem powerPairs_card_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (hbig : 2048 ≤ H) :
    (powerPairs n m H).card ≤ 5*m := by
  have hs : powerPairs n m H ⊆ (Icc 1 m.sqrt ×ˢ Icc 1 (2*H)) ∪ (Icc 1 m ×ˢ Icc 1 3) := by
    rintro ⟨p,a⟩ h
    obtain ⟨hpm,hp,ha,hn⟩ := (mem_powerPairs hm hH).mp h
    by_cases hps : p ≤ m.sqrt
    · exact mem_union_left _ (mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.pos,hps⟩,(mem_product.mp (mem_filter.mp h).1).2⟩)
    · have hu : a ≤ 3 := by
        by_contra! hgt
        have hg : m+1 ≤ p*p := by rw [Nat.le_sqrt] at hps; omega
        have h1 := Nat.mul_le_mul hg hg
        rw [show p*p*(p*p) = p^4 by ring] at h1
        have h2 : n < (m+1)*(m+1) := by rw [hm]; exact Nat.lt_succ_sqrt _
        exact h2.not_ge (h1.trans ((Nat.pow_le_pow_right hp.pos hgt).trans hn))
      exact mem_union_right _ (mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.pos,hpm⟩,mem_Icc.mpr ⟨ha,hu⟩⟩)
  have h2 : H ≤ m.sqrt := by
    rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 128)).trans
      (height_128_le hH hbig)
  have h3 := (Nat.mul_le_mul_left m.sqrt h2).trans (Nat.sqrt_le m)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  rw [mul_left_comm m.sqrt 2]
  omega

theorem rawVisitsAt_le (n m W : ℕ) {d : ℕ} (hd : 0 < d) :
    rawVisitsAt n m W d ≤ W/d + 1 + m/d := by
  have heq : Icc 1 m = Ioc 0 m := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold rawVisitsAt
  rw [heq, interval_multiple_card _ _ _ (Nat.sub_le ..), Nat.Ioc_filter_dvd_card_eq_div]
  have h : n/d ≤ ((n-W)+W)/d := Nat.div_le_div_right (by omega)
  rw [Nat.add_div hd] at h
  have h0 := Nat.zero_le (W/d)
  split at h <;> omega

theorem pow_sum_div_le (R n : ℕ) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) :
    (∑ pa ∈ powerPairs n m H, R / pa.1 ^ pa.2) ≤ 8*R*ell := by
  let f : ℕ × ℕ → ℝ := fun pa => (R:ℝ) / ((pa.1 ^ pa.2:ℕ):ℝ)
  have hbase : (∑ pa ∈ m.primesLE ×ˢ Icc 1 (2*H), f pa) ≤ 8*(R:ℝ)*ell := by
    rw [sum_product]
    have hu := mul_le_mul_of_nonneg_left (all_prime_power_sum_le hH hell (2*H)) (Nat.cast_nonneg R)
    rw [mul_sum, mul_left_comm, ← mul_assoc] at hu
    simpa only [mul_sum, mul_one_div, f] using hu
  have hsub : (∑ pa ∈ powerPairs n m H, f pa) ≤ 8*(R:ℝ)*ell :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; unfold f; positivity)).trans hbase
  have h' : (∑ pa ∈ powerPairs n m H, ((R / pa.1 ^ pa.2 : ℕ):ℝ)) ≤
      8*(R:ℝ)*ell := le_trans (sum_le_sum fun _ _ => Nat.cast_div_le) hsub
  exact_mod_cast h'

theorem sieveVisits_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    sieveVisits n m W H ≤ 21*W*ell := by
  have hsum : sieveVisits n m W H ≤
      ∑ pa ∈ powerPairs n m H, (W / pa.1^pa.2 + 1 + m / pa.1^pa.2) := by
    refine sum_le_sum ?_
    rintro ⟨p,a⟩ h
    have hp := ((mem_powerPairs hm hH).mp h).2.1
    exact rawVisitsAt_le _ _ _ (pow_pos hp.pos _)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  have h1 := pow_sum_div_le W n hH hell
  have h2 := pow_sum_div_le m n hH hell
  have h3 := powerPairs_card_le hm hH hbig
  have h4 := Nat.mul_le_mul_right ell hw
  have h5 : W ≤ W*ell := Nat.le_mul_of_pos_right W (by omega)
  nlinarith only [hsum,h1,h2,h3,h4,h5,hw]

theorem initialMarks_le (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1) :
    initialMarks m ≤ 4*m*ell := by
  have h : (∑ p ∈ m.primesLE, ((m/p:ℕ):ℝ)) ≤ 4*(m:ℝ)*ell := by
    have h' := mul_le_mul_of_nonneg_left (prime_recip_sum_le hH hell) (Nat.cast_nonneg m)
    rw [mul_sum] at h'
    refine le_trans (sum_le_sum (g:=fun p : ℕ => (m:ℝ)*(1 / (p:ℝ))) ?_) (h'.trans_eq (by ring))
    intro p _
    exact Nat.cast_div_le.trans_eq (by ring)
  unfold initialMarks
  exact_mod_cast h

theorem sieveWork_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    sieveWork n m W H ≤ 34*W*ell := by
  unfold sieveWork
  have ha : W ≤ W*ell := Nat.le_mul_of_pos_right W (by omega)
  have hb := Nat.mul_le_mul_right ell hw
  have hi := initialMarks_le hH hell
  have hp := prime_count_le m
  have hpa := powerPairs_card_le hm hH hbig
  have hv := sieveVisits_le hm hH hell hw hbig
  have hc := V_card_le (n:=n) hw
  nlinarith only [ha,hb,hi,hp,hpa,hv,hc,hw]

end BSV2.Boundary
