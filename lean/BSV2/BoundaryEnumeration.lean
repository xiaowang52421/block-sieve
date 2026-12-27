import BSV2.BoundaryProgram

/-!
Enumerating the actual divisor lists by products of prime powers. The
recursive routine multiplies by p once per successive exponent. Its step
count includes the empty list, headers, input list visits and output slots.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell v p x K a : ℕ}

/-- Generate x, xp, ..., x p^(k-1) by a single loop. -/
def powerRun (p : ℕ) (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => x :: powerRun p (x*p) k

theorem powerRun_length (p x k : ℕ) : (powerRun p x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [powerRun,ih]

theorem mem_powerRun {z k : ℕ} :
    z ∈ powerRun p x k ↔ ∃ j < k, z = x*p^j := by
  induction k generalizing x with
  | zero => simp [powerRun]
  | succ k ih =>
    rw [powerRun,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨0, Nat.succ_pos _, by simp⟩
      · exact ⟨j+1, Nat.succ_lt_succ hj, by rw [pow_succ',mul_assoc]⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero => left; simp
      | succ j => exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj,by rw [pow_succ',mul_assoc]⟩

/-- Input is a nonrepeating list of primes with a random-access exponent
array. With increasing primes, the smallest prime is the fastest coordinate. -/
def enumerate (e : ℕ → ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p::ps => (enumerate e ps).flatMap fun x => powerRun p x (e p+1)

def enumSteps (e : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p::ps => enumSteps e ps + 1 + (enumerate e ps).length +
      (enumerate e (p::ps)).length

def primeProduct (e : ℕ → ℕ) (ps : List ℕ) := (ps.map fun p => p^(e p)).prod

theorem primeProduct_cons (e : ℕ → ℕ) (p : ℕ) (ps : List ℕ) :
    primeProduct e (p::ps) = primeProduct e ps * p^(e p) := by
  simp [primeProduct,mul_comm]

theorem enumerate_length_cons (e : ℕ → ℕ) (p : ℕ) (ps : List ℕ) :
    (enumerate e (p::ps)).length = (enumerate e ps).length * (e p + 1) := by
  simp only [enumerate,List.length_flatMap,powerRun_length,List.map_const',
    List.sum_replicate,smul_eq_mul]

theorem enumerate_length_pos (e : ℕ → ℕ) (ps : List ℕ) : 0 < (enumerate e ps).length := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [enumerate_length_cons]
    exact Nat.mul_pos ih (Nat.succ_pos _)

theorem primeProduct_pos {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, p.Prime) :
    0 < primeProduct e ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [primeProduct_cons]
    exact Nat.mul_pos (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      (Nat.pow_pos (h p List.mem_cons_self).pos)

theorem mem_enumerate {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, p.Prime) :
    x ∈ enumerate e ps ↔ x ∣ primeProduct e ps := by
  induction ps generalizing x with
  | nil => simp [enumerate,primeProduct]
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    rw [enumerate, List.mem_flatMap,primeProduct_cons,Nat.dvd_mul]
    constructor
    · rintro ⟨d,hd,hy⟩
      obtain ⟨j,hj,rfl⟩ := mem_powerRun.mp hy
      exact ⟨d,p^j,(ih ht).mp hd,Nat.pow_dvd_pow _ (Nat.le_of_lt_succ hj),rfl⟩
    · rintro ⟨d,y,hd,hy,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
      exact ⟨d,(ih ht).mpr hd,mem_powerRun.mpr ⟨j,Nat.lt_succ_of_le hj,rfl⟩⟩

theorem enumerate_finset {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, p.Prime) :
    (enumerate e ps).toFinset = (primeProduct e ps).divisors := by
  ext x
  rw [List.mem_toFinset,mem_enumerate e h,Nat.mem_divisors,and_iff_left (primeProduct_pos e h).ne']

theorem enumerate_length {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) : (enumerate e ps).length = tau (primeProduct e ps) := by
  induction ps with
  | nil => exact tau_one.symm
  | cons p ps ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hnd
    have hpr : ∀ q ∈ ps, q.Prime := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have hc : Nat.Coprime (primeProduct e ps) (p^(e p)) := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.pow_left
      unfold primeProduct
      rw [← List.prod_toFinset _ ht]
      refine Nat.Coprime.prod_right fun q hq => ?_
      apply Nat.Coprime.pow_right
      have hq' := List.mem_toFinset.mp hq
      exact (Nat.coprime_primes hp (hpr q hq')).mpr (fun hpe => hn (hpe ▸ hq'))
    rw [enumerate_length_cons,primeProduct_cons,tau_mul hc,tau_prime_power hp,ih hpr ht]

theorem enumerate_nodup {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) : (enumerate e ps).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(enumerate e ps : Multiset ℕ))).mp
  change (enumerate e ps).toFinset.card = (enumerate e ps).length
  rw [enumerate_finset e h,enumerate_length e h hnd]
  rfl

theorem enumSteps_le {ps : List ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ ps, 0 < e p) :
    enumSteps e ps + 3 ≤ 4 * (enumerate e ps).length := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    have hs := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    have ht := enumerate_length_pos e ps
    have hdouble : 2*(enumerate e ps).length ≤ (enumerate e (p::ps)).length := by
      rw [enumerate_length_cons,mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [enumSteps]
    omega

/-- The suffix of the increasing prime array after the pivot. -/
def tailPrimes (v p : ℕ) : List ℕ := (v.primeFactors.filter fun q => ¬ q ≤ p).sort (· ≤ ·)

def tailList (v p : ℕ) : List ℕ := enumerate (v.factorization ·) (tailPrimes v p)

theorem mem_tailPrimes {q : ℕ} : q ∈ tailPrimes v p ↔ q ∈ v.primeFactors ∧ p < q := by
  simp [tailPrimes,not_le]

theorem tailPrimes_prime (v p : ℕ) : ∀ q ∈ tailPrimes v p, q.Prime :=
  fun _ hq => Nat.prime_of_mem_primeFactors (mem_tailPrimes.mp hq).1

theorem primeProduct_tail (v p : ℕ) :
    primeProduct (v.factorization ·) (tailPrimes v p) = tailProd v p := by
  unfold primeProduct tailPrimes
  rw [← List.prod_toFinset _ (sort_nodup ..),sort_toFinset]
  rfl

theorem tailList_toFinset (hv : 0 < v) (p : ℕ) :
    (tailList v p).toFinset = tailDivisors v p := by
  rw [tailList,enumerate_finset _ (tailPrimes_prime v p),primeProduct_tail,tailDivisors_eq hv]

theorem tailList_nodup (v p : ℕ) : (tailList v p).Nodup :=
  enumerate_nodup _ (tailPrimes_prime v p) (sort_nodup ..)

theorem tailList_length (hv : 0 < v) (p : ℕ) :
    (tailList v p).length = (tailDivisors v p).card := by
  rw [← tailList_toFinset hv,List.toFinset_card_of_nodup (tailList_nodup ..)]

theorem tailList_full (hv : 0 < v) : (tailList v 0).toFinset = v.divisors := by
  rw [tailList_toFinset hv,tailDivisors,prefix_zero,Nat.div_one]

theorem full_length (hv : 0 < v) : (tailList v 0).length = tau v := by
  rw [← List.toFinset_card_of_nodup (tailList_nodup ..),tailList_full hv]
  rfl

theorem tailSteps_le (hv : 0 < v) (p : ℕ) :
    enumSteps (v.factorization ·) (tailPrimes v p) ≤ 4*(tailDivisors v p).card := by
  rw [← tailList_length hv]
  exact (Nat.le_add_right _ 3).trans
    (enumSteps_le _ fun _ h => factorization_pos (mem_tailPrimes.mp h).1)

theorem fullSteps_le (hv : 0 < v) :
    enumSteps (v.factorization ·) (tailPrimes v 0) ≤ 4*tau v := by
  have h := tailSteps_le hv 0
  rw [tailDivisors,prefix_zero,Nat.div_one] at h
  exact h

def rootList (v K : ℕ) : List ℕ := tailList v (pivot v K)

theorem rootList_exact (hv : 0 < v) (K : ℕ) :
    (rootList v K).Nodup ∧ (rootList v K).toFinset = packetRoots v K :=
  ⟨tailList_nodup ..,tailList_toFinset hv _⟩

def rootEnumeration (n m W H ell : ℕ) : ℕ :=
  ∑ v ∈ regular n m W H ell,
    enumSteps (v.factorization ·) (tailPrimes v (pivot v (packetCap H ell)))

theorem rootEnumeration_le (n m W H ell : ℕ) :
    rootEnumeration n m W H ell ≤ 4 * requestCount n m W H ell := by
  rw [rootEnumeration,requestCount,mul_sum]
  exact sum_le_sum fun _ h => tailSteps_le (v_pos (mem_regular.mp h).1) _

end BSV2.Boundary
