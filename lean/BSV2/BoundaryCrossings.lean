import BSV2.BoundaryRough

/-!
Summed cost of the actual crossing states (v,p,c) over all prime prefixes.
A subsequent module relates the recursive traversal to this finite count.
-/

namespace BSV2.Boundary
open Finset

variable {n m W H ell p v c : ℕ}

def tailProd (v p : ℕ) : ℕ :=
  ∏ q ∈ v.primeFactors with ¬ q ≤ p, q ^ (v.factorization q)

theorem prefix_pos (v p : ℕ) : 0 < prefixProd v p := by
  unfold prefixProd
  exact prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos _

theorem tail_pos (v p : ℕ) : 0 < tailProd v p := by
  unfold tailProd
  exact prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos _

theorem prefix_mul_tail (hv : 0 < v) (p : ℕ) : prefixProd v p * tailProd v p = v := by
  unfold prefixProd tailProd
  rw [prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hv.ne').symm

theorem prefix_dvd (hv : 0 < v) (p : ℕ) : prefixProd v p ∣ v :=
  ⟨_,(prefix_mul_tail hv p).symm⟩

theorem tail_div (hv : 0 < v) (p : ℕ) : v/(prefixProd v p) = tailProd v p :=
  Nat.div_eq_of_eq_mul_right (prefix_pos _ _) (prefix_mul_tail hv p).symm

theorem tailDivisors_eq (hv : 0 < v) (p : ℕ) :
    tailDivisors v p = (tailProd v p).divisors := by rw [tailDivisors, tail_div hv]

theorem tailDivisors_card (hv : 0 < v) (p : ℕ) :
    (tailDivisors v p).card = tau (tailProd v p) := by rw [tailDivisors_eq hv]; rfl

theorem tail_dvd (hv : 0 < v) (hc : c ∈ tailDivisors v p) : c ∣ v :=
  dvd_trans (Nat.dvd_of_mem_divisors hc) (Nat.div_dvd_of_dvd (prefix_dvd hv _))

theorem tail_coprime_all {a : ℕ} (v : ℕ) (ha : 0 < a) (hap : a ≤ p) :
    a.Coprime (tailProd v p) := by
  unfold tailProd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hm,hgt⟩ := mem_filter.mp hq
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact (Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mpr
    fun hd => hgt ((Nat.le_of_dvd ha hd).trans hap)

theorem prefix_coprime_tail (v p : ℕ) : (prefixProd v p).Coprime (tailProd v p) := by
  unfold prefixProd
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hm,hle⟩ := mem_filter.mp hq
  exact Nat.Coprime.pow_left _ (tail_coprime_all _ (Nat.prime_of_mem_primeFactors hm).pos hle)

theorem tau_prefix_mul_tail (hv : 0 < v) (p : ℕ) :
    tau (prefixProd v p) * (tailDivisors v p).card = tau v := by
  rw [tailDivisors_card hv, ← tau_mul (prefix_coprime_tail _ _), prefix_mul_tail hv]

theorem prefix_bound (v : ℕ) (hp : 0 < p) :
    prefixProd v p ≤ p^(bigOmega v) := by
  let s := v.primeFactors.filter (· ≤ p)
  calc
    _ ≤ ∏ q ∈ s, p ^ (v.factorization q) := by
      exact prod_le_prod fun _ hq => Nat.pow_le_pow_left (mem_filter.mp hq).2 _
    _ = p^(∑ q ∈ s, v.factorization q) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hp (sum_le_sum_of_subset (filter_subset _ _))

def primeLevel (p : ℕ) : ℕ := Nat.log 2 (Nat.log 2 p)

theorem level_bounds (hp : 2 ≤ p) :
    2^(2^(primeLevel p)) ≤ p ∧ p < (2^(2^(primeLevel p)))^2 := by
  have hl : 0 < Nat.log 2 p := Nat.log_pos (by decide) hp
  have hu : 2^(primeLevel p) ≤ Nat.log 2 p := Nat.pow_log_le_self _ hl.ne'
  have hp' : p ≠ 0 := by omega
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans (Nat.pow_log_le_self _ hp')
  · rw [← pow_mul, ← pow_succ]
    exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_pow_succ_log_self (by decide) _)

theorem level_in_range (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hv : v ∈ V n m W) (hp : p ∈ v.primeFactors) :
    primeLevel p ∈ range ell := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h1 := (Nat.le_of_mem_primeFactors hp).trans (v_le hm hv)
  have h2 : Nat.log 2 p < 2*H :=
    Nat.log_lt_of_lt_pow hprime.ne_zero (h1.trans_lt (product_height hm hH))
  have h3 : 2*H ≤ 2^ell := by
    rw [hell, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
  exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.log_pos (by decide) hprime.two_le).ne'
    (h2.trans_le h3))

theorem crossing_rough (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) (hp : p ∈ v.primeFactors) :
    crossings m v p ⊆ candidateTails m (2^(primeLevel p)) (8192*ell^2) v := by
  intro c hc
  obtain ⟨hcd,hcm,hcross⟩ := mem_filter.mp hc
  have hv0 := v_pos (mem_regular.mp hv).1
  have hcp := Nat.pos_of_mem_divisors hcd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlevel := level_bounds hprime.two_le
  let Z := 2^(2^(primeLevel p))
  have hz : 0 < Z := by unfold Z; positivity
  have hsmall : prefixProd v p ≤ Z^(8192*ell^2) := by
    calc
      _ ≤ p^(bigOmega v) := prefix_bound _ hprime.pos
      _ ≤ (Z^2)^(bigOmega v) := Nat.pow_le_pow_left hlevel.2.le _
      _ ≤ (Z^2)^(4096*ell^2) :=
        Nat.pow_le_pow_right (pow_pos hz _) (regular_omega_le hell hv)
      _ = _ := by rw [← pow_mul]; congr 1; ring
  refine mem_filter.mpr ⟨mem_rough.mpr ⟨⟨hcp,hcm⟩,hcross.trans_le
    (Nat.mul_le_mul_left c hsmall),?_⟩,tail_dvd hv0 hcd⟩
  intro a ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  rw [tailDivisors_eq hv0] at hcd
  exact Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hcd)
    (tail_coprime_all v hl (hu.trans hlevel.1))

theorem crossing_card_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) (hp : p ∈ v.primeFactors) :
    (crossings m v p).card ≤ roughMass m ell v := by
  have hi := level_in_range hm hH hell (mem_regular.mp hv).1 hp
  exact (card_le_card (crossing_rough hell hv hp)).trans
    (single_le_sum (f:=fun j => (candidateTails m (2^j) (8192*ell^2) v).card)
      (fun _ _ => Nat.zero_le _) hi)

/-- The number of children generated if every crossing state at every prime
prefix is expanded, including prefixes longer than the initial query. -/
def splitChildren (m v : ℕ) : ℕ :=
  ∑ p ∈ v.primeFactors, (v.factorization p+1) * (crossings m v p).card

theorem children_point_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hv : v ∈ regular n m W H ell) :
    splitChildren m v ≤ 8192*ell^2 * roughMass m ell v := by
  have hc : (∑ p ∈ v.primeFactors, (v.factorization p+1)) =
      bigOmega v + v.primeFactors.card := by simp [bigOmega,sum_add_distrib]
  have h1 := primeCount_le_omega v
  have h2 := regular_omega_le hell hv
  calc
    _ ≤ ∑ p ∈ v.primeFactors, (v.factorization p+1) * roughMass m ell v :=
      sum_le_sum fun _ hp => Nat.mul_le_mul_left _ (crossing_card_le hm hH hell hv hp)
    _ ≤ _ := by rw [← sum_mul,hc]; exact Nat.mul_le_mul_right _ (by omega)

theorem splitChildren_sum_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) :
    ∑ v ∈ regular n m W H ell, splitChildren m v ≤ 402702336 * W * ell^5 := by
  calc
    _ ≤ ∑ v ∈ regular n m W H ell, 8192*ell^2 * roughMass m ell v :=
      sum_le_sum fun _ hv => children_point_le hm hH hell hv
    _ ≤ 8192*ell^2 * (49158 * W * ell^3) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (regular_subset ..)).trans
        (roughMass_sum_le n hw (by omega)))
    _ = _ := by ring

end BSV2.Boundary
