import BSV2.BoundarySieve

/-!
Divisor data and the exact relationship between the segmented sieve and prime
exponents. No table of all divisors of v is assumed in the work count.
-/
namespace BSV2.Boundary

open Finset
variable {n m W H ell v p : ℕ}

def bigOmega (v : ℕ) : ℕ := ∑ p ∈ v.primeFactors, v.factorization p

theorem bigOmega_eq (v : ℕ) : bigOmega v = v.primeFactorsList.length := by
  rw [← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_sum_factorization]
  rfl

theorem factorization_pos (hp : p ∈ v.primeFactors) : 0 < v.factorization p := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact hp.factorization_pos_of_dvd hn hd

theorem omega_power (hv : 0 < v) : 2^(bigOmega v) ≤ v := by
  calc
    _ = ∏ p ∈ v.primeFactors, 2 ^ (v.factorization p) :=
      (prod_pow_eq_pow_sum v.primeFactors (v.factorization ·) 2).symm
    _ ≤ ∏ p ∈ v.primeFactors, p ^ (v.factorization p) :=
      prod_le_prod fun _ hp => Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = _ := (Nat.prod_primeFactors_pow_factorization hv.ne').symm

theorem omega_height (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hv : v ∈ V n m W) : bigOmega v ≤ 2*H := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  exact (omega_power (v_pos hv)).trans ((v_le hm hv).trans (product_height hm hH).le)

theorem primeCount_le_omega (v : ℕ) : v.primeFactors.card ≤ bigOmega v := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun _ hp => factorization_pos hp

theorem tau_ge_binary (hv : 0 < v) : 2^v.primeFactors.card ≤ tau v := by
  unfold tau
  rw [Nat.card_divisors hv.ne']
  calc
    _ = ∏ _p ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ _ := prod_le_prod fun _ hp => Nat.succ_le_succ (factorization_pos hp)

theorem regular_distinct_le (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) : v.primeFactors.card ≤ 30*ell := by
  obtain ⟨hpos,ht,_⟩ := mem_regular.mp hv
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [mul_comm 30, pow_mul]
  exact (tau_ge_binary (v_pos hpos)).trans
    (ht.trans (Nat.pow_le_pow_left (log_height hell).le _))

theorem regular_omega_le (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) : bigOmega v ≤ 4096*ell^2 := by
  obtain ⟨_,_,hcap⟩ := mem_regular.mp hv
  calc
    _ ≤ v.primeFactors.card * (80*ell) := by
      simpa only [bigOmega, smul_eq_mul] using sum_le_card_nsmul v.primeFactors (v.factorization ·)
        (80*ell) hcap
    _ ≤ 30*ell*(80*ell) := Nat.mul_le_mul_right _ (regular_distinct_le hell hv)
    _ ≤ _ := by nlinarith

/-- Each p > m dividing v occurs just once, and there can be at most one such prime. -/
theorem unvisited_count_le (hv : v < (m+1)*(m+1)) :
    (∑ p ∈ v.primeFactors with ¬ p ≤ m, v.factorization p) ≤ 1 := by
  have hc : (v.primeFactors.filter (fun p => ¬ p ≤ m)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨hp,hmp⟩ := mem_filter.mp hp
    obtain ⟨hq,hmq⟩ := mem_filter.mp hq
    obtain ⟨hp,hdp,hv0⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hq,hdq,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra h
    have h1 := (Nat.coprime_primes hp hq).mpr h
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) (h1.mul_dvd_of_dvd_of_dvd hdp hdq)
    exact hv.not_ge ((Nat.mul_le_mul (by omega : m+1 ≤ p) (by omega : m+1 ≤ q)).trans h2)
  calc
    _ ≤ ∑ _p ∈ v.primeFactors.filter (fun p => ¬ p ≤ m), 1 := by
      refine sum_le_sum ?_
      intro p h
      obtain ⟨hp,hmp⟩ := mem_filter.mp h
      obtain ⟨hp,_,hv0⟩ := Nat.mem_primeFactors.mp hp
      by_contra! he
      have hd : p^2 ∣ v := (hp.pow_dvd_iff_le_factorization hv0).mpr he
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hd
      rw [sq] at hle
      exact hv.not_ge ((Nat.mul_le_mul (by omega : m+1 ≤ p) (by omega : m+1 ≤ p)).trans hle)
    _ ≤ _ := by simpa using hc

theorem omega_le_visible (hv : v < (m+1)*(m+1)) :
    bigOmega v ≤ (∑ p ∈ m.primesLE, v.factorization p) + 1 := by
  have hsub : v.primeFactors.filter (· ≤ m) ⊆ m.primesLE := by
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpm,Nat.prime_of_mem_primeFactors hp⟩
  unfold bigOmega
  rw [← sum_filter_add_sum_filter_not v.primeFactors (· ≤ m)]
  exact Nat.add_le_add (sum_le_sum_of_subset hsub) (unvisited_count_le hv)

theorem visible_eq_power_visits (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hv : v ∈ V n m W) :
    (∑ p ∈ m.primesLE, v.factorization p) =
      ∑ pa ∈ powerPairs n m H, if pa.1^pa.2 ∣ v then (1:ℕ) else 0 := by
  let full := m.primesLE ×ˢ Icc 1 (2*H)
  let chi : ℕ × ℕ → ℕ := fun pa => if pa.1^pa.2 ∣ v then 1 else 0
  have h1 : ∑ pa ∈ powerPairs n m H, chi pa = ∑ pa ∈ full, chi pa := by
    apply sum_subset (filter_subset _ _)
    intro pa hpa hn
    have he : ¬pa.1^pa.2 ∣ v := by
      intro h
      exact hn (mem_filter.mpr ⟨hpa,(Nat.le_of_dvd (v_pos hv) h).trans (v_le hm hv)⟩)
    simp [chi,he]
  change _ = ∑ pa ∈ powerPairs n m H, chi pa
  rw [h1]
  unfold full
  rw [sum_product]
  refine sum_congr rfl fun p hp => ?_
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hvp : v ≤ p^(2*H) :=
    (v_le hm hv).trans ((product_height hm hH).le.trans (Nat.pow_le_pow_left hprime.two_le _))
  rw [Nat.factorization_eq_card_pow_dvd v hprime,
    Nat.Ico_filter_pow_dvd_eq hprime (v_pos hv).ne' hvp, card_eq_sum_ones, sum_filter]

theorem visible_sum_eq (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (W : ℕ) :
    (∑ v ∈ V n m W, ∑ p ∈ m.primesLE, v.factorization p) =
      ∑ pa ∈ powerPairs n m H, counts n m W (pa.1^pa.2) := by
  calc
    _ = ∑ v ∈ V n m W, ∑ pa ∈ powerPairs n m H,
        if pa.1^pa.2 ∣ v then (1:ℕ) else 0 := by
      exact sum_congr rfl fun _ hv => visible_eq_power_visits hm hH hv
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [counts, card_eq_sum_ones, sum_filter]

theorem counts_le_raw (n m W d : ℕ) : counts n m W d ≤ rawVisitsAt n m W d := by
  unfold counts V rawVisitsAt
  rw [filter_union]
  exact card_union_le _ _

theorem omega_sum_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    (∑ v ∈ V n m W, bigOmega v) ≤ 23*W*ell := by
  calc
    _ ≤ ∑ v ∈ V n m W, ((∑ p ∈ m.primesLE, v.factorization p) + 1) :=
      sum_le_sum fun _ hv => omega_le_visible (v_below_square hm hv)
    _ = (∑ pa ∈ powerPairs n m H, counts n m W (pa.1^pa.2)) + (V n m W).card := by
      rw [sum_add_distrib, visible_sum_eq hm hH, ← card_eq_sum_ones]
    _ ≤ sieveVisits n m W H + 2*W :=
      Nat.add_le_add (sum_le_sum fun _ _ => counts_le_raw ..) (V_card_le hw)
    _ ≤ _ := by
      have hh := sieveVisits_le hm hH hell hw hbig
      have hle : W ≤ W * ell := Nat.le_mul_of_pos_right W (by omega)
      nlinarith only [hh,hle]

theorem omega_initial_sum_le (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hbig : 2048 ≤ H) :
    (∑ j ∈ Icc 1 m, bigOmega j) ≤ 23*m*ell := by
  have hs : Icc 1 m ⊆ V (m*m) m m := subset_union_right
  exact (sum_le_sum_of_subset hs).trans
    (omega_sum_le (Nat.sqrt_eq m).symm hH hell (Nat.le_refl _) hbig)

end BSV2.Boundary
