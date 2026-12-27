import BSV2.BoundaryCrossings

/-!
The maximal prefix and the number of initial requests, together with the
actual loop sizes for building and reversing the tables T_(j,i).  The sentinel
prime 0 encodes the empty prefix of product 1.
-/
namespace BSV2.Boundary
open Finset

variable {n m W H ell v p q K : ℕ}

theorem prefix_zero (v : ℕ) : prefixProd v 0 = 1 := by
  have hem : v.primeFactors.filter (· ≤ 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hp,hx0⟩ := mem_filter.mp hx
    exact (Nat.prime_of_mem_primeFactors hp).pos.not_ge hx0
  rw [prefixProd,hem,prod_empty]

theorem prefix_eq_self (hv : 0 < v) (hp : ∀ q ∈ v.primeFactors, q ≤ p) :
    prefixProd v p = v := by
  rw [prefixProd, filter_eq_self.mpr hp]
  exact (Nat.prod_primeFactors_pow_factorization hv.ne').symm

theorem coprime_next (hq : q ∈ v.primeFactors) (hpq : p < q) :
    (prefixProd v p).Coprime q := by
  unfold prefixProd
  refine Nat.Coprime.prod_left ?_
  intro r hr
  obtain ⟨hr,hrp⟩ := mem_filter.mp hr
  apply Nat.Coprime.pow_left
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr)
    (Nat.prime_of_mem_primeFactors hq)).mpr (by omega)

theorem prefix_next (hq : q ∈ v.primeFactors) (hpq : p < q)
    (hn : ∀ r ∈ v.primeFactors, p < r → q ≤ r) :
    prefixProd v q = q^(v.factorization q) * prefixProd v p := by
  have he : v.primeFactors.filter (· ≤ q) = insert q (v.primeFactors.filter (· ≤ p)) := by
    ext r
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hr,hle⟩
      by_cases h : r ≤ p
      · exact Or.inr ⟨hr,h⟩
      · exact Or.inl (Nat.le_antisymm hle (hn r hr (by omega)))
    · rintro (rfl|⟨hr,hp⟩)
      · exact ⟨hq,le_rfl⟩
      · exact ⟨hr,by omega⟩
  have hno : q ∉ v.primeFactors.filter (· ≤ p) := by
    intro h
    exact hpq.not_ge (mem_filter.mp h).2
  unfold prefixProd
  rw [he,prod_insert hno]

theorem tau_next (hq : q ∈ v.primeFactors) (hpq : p < q)
    (hn : ∀ r ∈ v.primeFactors, p < r → q ≤ r) :
    tau (prefixProd v q) = (v.factorization q + 1) * tau (prefixProd v p) := by
  rw [prefix_next hq hpq hn, tau_mul ((coprime_next hq hpq).symm.pow_left _),
    tau_prime_power (Nat.prime_of_mem_primeFactors hq)]

def packetCap (H ell : ℕ) : ℕ := H / ell^6

def IsPacketPrefix (v K p : ℕ) : Prop :=
  tau (prefixProd v p) ≤ K ∧ ∀ q ∈ v.primeFactors, p < q → K < tau (prefixProd v q)

def eligiblePrefixes (v K : ℕ) : Finset ℕ :=
  (insert 0 v.primeFactors).filter fun p => tau (prefixProd v p) ≤ K

def pivot (v K : ℕ) : ℕ := (eligiblePrefixes v K).sup id

theorem pivot_mem (v : ℕ) (hk : 0 < K) : pivot v K ∈ eligiblePrefixes v K := by
  have hn : (eligiblePrefixes v K).Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_insert_self .., ?_⟩⟩
    rw [prefix_zero,tau_one]
    exact hk
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ hn id
  rw [pivot,he]
  exact hi

theorem pivot_valid (v : ℕ) (hk : 0 < K) : IsPacketPrefix v K (pivot v K) := by
  refine ⟨(mem_filter.mp (pivot_mem v hk)).2,?_⟩
  intro q hq hgt
  by_contra! hle
  have hin : q ∈ eligiblePrefixes v K := mem_filter.mpr ⟨mem_insert_of_mem hq,hle⟩
  have hbad : q ≤ pivot v K := le_sup (f:=id) hin
  exact hgt.not_ge hbad

theorem packet_bound_at_prefix (hv : 0 < v) (hp : IsPacketPrefix v K p)
    (hc : ∀ q ∈ v.primeFactors, v.factorization q ≤ 80*ell) :
    K * (tailDivisors v p).card ≤ K + (80*ell+1)*tau v := by
  by_cases hem : (v.primeFactors.filter (p < ·)).Nonempty
  · let S := v.primeFactors.filter (p < ·)
    let q := S.min' hem
    obtain ⟨hq,hpq⟩ := mem_filter.mp (min'_mem S hem)
    have hnext : ∀ r ∈ v.primeFactors, p < r → q ≤ r := by
      intro r hr hpr
      exact min'_le S r (mem_filter.mpr ⟨hr,hpr⟩)
    have hineq : K ≤ (80*ell+1) * tau (prefixProd v p) := by
      have hl := hp.2 q hq hpq
      rw [tau_next hq hpq hnext] at hl
      exact hl.le.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hc _ hq)))
    calc
      _ ≤ (80*ell+1) * tau (prefixProd v p) * (tailDivisors v p).card :=
        Nat.mul_le_mul_right _ hineq
      _ = (80*ell+1) * tau v := by rw [mul_assoc,tau_prefix_mul_tail hv p]
      _ ≤ _ := Nat.le_add_left _ _
  · have hmax : ∀ q ∈ v.primeFactors, q ≤ p := by
      intro q hq
      exact Nat.le_of_not_gt (fun h => hem ⟨q,mem_filter.mpr ⟨hq,h⟩⟩)
    rw [tailDivisors, prefix_eq_self hv hmax, Nat.div_self hv, Nat.divisors_one, card_singleton,
        mul_one]
    exact Nat.le_add_right _ _

def packetRoots (v K : ℕ) : Finset ℕ := tailDivisors v (pivot v K)

def requestCount (n m W H ell : ℕ) : ℕ :=
  ∑ v ∈ regular n m W H ell, (packetRoots v (packetCap H ell)).card

theorem packetCap_pos (hk : ell^6 ≤ H) (he : 1 ≤ ell) : 0 < packetCap H ell :=
  Nat.div_pos hk (Nat.pow_pos he)

theorem packetCap_bounds (hk : ell^6 ≤ H) (he : 1 ≤ ell) :
    packetCap H ell * ell^6 ≤ H ∧ H ≤ 2*packetCap H ell*ell^6 := by
  have hp := packetCap_pos hk he
  have h1 : H < packetCap H ell * ell^6 + ell^6 :=
    Nat.lt_div_mul_add (Nat.pow_pos he)
  have h2 : ell^6 ≤ packetCap H ell * ell^6 := Nat.le_mul_of_pos_left _ hp
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  rw [mul_assoc 2]
  omega

theorem requestCount_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hk : ell^6 ≤ H) :
    requestCount n m W H ell ≤ 974*W*ell^7 := by
  let K := packetCap H ell
  have he : 1 ≤ ell := by omega
  have hp : 0 < K := packetCap_pos hk he
  have hbound : H ≤ 2*K*ell^6 := (packetCap_bounds hk he).2
  apply Nat.le_of_mul_le_mul_left _ hp
  have ht : (80*ell+1) ≤ 81*ell := by omega
  have hone : 1 ≤ ell^7 := one_le_pow₀ he
  unfold requestCount
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ regular n m W H ell, (K+(80*ell+1)*tau v) := by
      refine sum_le_sum ?_
      intro v hv
      exact packet_bound_at_prefix (v_pos (mem_regular.mp hv).1) (pivot_valid _ hp)
        (mem_regular.mp hv).2.2
    _ = (regular n m W H ell).card * K +
        (80*ell+1) * ∑ v ∈ regular n m W H ell, tau v := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
    _ ≤ 2*W*K + (81*ell) * (6*W*(2*K*ell^6)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (regular_card_le n H ell hw))
        (Nat.mul_le_mul ht ((regular_tau_sum_le hm hH hw ell).trans (Nat.mul_le_mul_left _ hbound)))
    _ ≤ 2*W*K*ell^7 + (81*ell) * (6*W*(2*K*ell^6)) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hone) _
    _ = _ := by ring

/-- Scan each j and its prime list, then one concatenation for each child of an eligible prefix. -/
def tableCost (m K : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 m, (1 + j.primeFactors.card +
    ∑ p ∈ j.primeFactors with tau (prefixProd j p) ≤ K, (j.factorization p+1))

theorem tableCost_point (j K : ℕ) :
    1 + j.primeFactors.card +
    (∑ p ∈ j.primeFactors with tau (prefixProd j p) ≤ K, (j.factorization p+1))
    ≤ 1 + 3*bigOmega j := by
  have h1 := primeCount_le_omega j
  have h2 : (∑ p ∈ j.primeFactors with tau (prefixProd j p) ≤ K, (j.factorization p+1))
      ≤ ∑ p ∈ j.primeFactors, (j.factorization p+1) :=
    sum_le_sum_of_subset (filter_subset _ _)
  conv_rhs at h2 => rw [sum_add_distrib,← card_eq_sum_ones]
  unfold bigOmega at *
  omega

theorem tableCost_le (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hbig : 2048 ≤ H) (K : ℕ) :
    tableCost m K ≤ 70 * m * ell := by
  calc
    _ ≤ ∑ j ∈ Icc 1 m, (1+3*bigOmega j) :=
      sum_le_sum fun j _ => tableCost_point j K
    _ ≤ _ := by
      rw [sum_add_distrib,← card_eq_sum_ones, ← mul_sum, Nat.card_Icc,Nat.add_sub_cancel]
      have h1 := omega_initial_sum_le hH hell hbig
      have he : m ≤ m * ell := Nat.le_mul_of_pos_right m (by omega)
      nlinarith only [he,h1]

end BSV2.Boundary
