import BSV2.Extension

/-! Finite part of the parameter selection. APR is not used to prove the lemmas in this file. -/
namespace BSV2.Supply
open Finset
variable {p L q a D : ℕ}

def candidates (L : ℕ) := (range (L+2)).filter (fun q => q.Prime ∧ q-1 ∣ L)

def usable (p L : ℕ) := (((candidates L).erase 2).erase 3).erase p

def allPrimes (L : ℕ) := ∏ q ∈ candidates L, q
def goodPrimes (p L : ℕ) := ∏ q ∈ usable p L, q

def base (p : ℕ) := if p=2 then 3 else 2
def aux (p L : ℕ) := base p ^ Nat.clog (base p) (6*(L+1))
def order (p L : ℕ) := aux p L * goodPrimes p L
def degree (p L : ℕ) := L * (aux p L).totient

theorem good {p L q : ℕ} (h : q ∈ usable p L) :
    q.Prime ∧ q-1 ∣ L ∧ q ≤ L+1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ p := by
  simp only [usable,mem_erase,candidates,mem_filter,mem_range] at h
  exact ⟨h.2.2.2.2.1,h.2.2.2.2.2,by omega,h.2.2.1,h.2.1,h.1⟩

theorem erase_bound (s : Finset ℕ) (ha : 0 < a) :
    (∏ q ∈ s, q) ≤ a * (∏ q ∈ s.erase a, q) := by
  by_cases h : a ∈ s
  · exact (mul_prod_erase s (fun q => q) h).symm.le
  · rw [erase_eq_of_notMem h]
    exact Nat.le_mul_of_pos_left _ ha

theorem loss (hp : 0 < p) (L : ℕ) : allPrimes L ≤ 6*p*goodPrimes p L := by
  unfold allPrimes goodPrimes
  calc
    _ ≤ 2*(∏ q ∈ (candidates L).erase 2, q) := erase_bound _ (by decide)
    _ ≤ 2*(3*(∏ q ∈ ((candidates L).erase 2).erase 3, q)) :=
      Nat.mul_le_mul_left _ (erase_bound _ (by decide))
    _ ≤ 2*(3*(p*(∏ q ∈ usable p L, q))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (erase_bound _ hp))
    _ = _ := by ring

theorem base_prime (p : ℕ) : (base p).Prime := by unfold base; split <;> decide
theorem base_bounds (p : ℕ) : 1 < base p ∧ base p ≤ 3 := by unfold base; split <;> decide
theorem base_coprime (hp : p.Prime) : p.Coprime (base p) := by
  rw [Nat.coprime_primes hp (base_prime _)]
  unfold base
  split <;> omega

theorem aux_bounds (p L : ℕ) : 6*(L+1) ≤ aux p L ∧ aux p L < 18*(L+1) := by
  have hb := base_bounds p
  have hh := Nat.clog_pos hb.1 (by omega : 1 < 6*(L+1))
  have ha := Nat.pow_pred_clog_lt_self (base p) (by omega : 1 < 6*(L+1))
  refine ⟨Nat.le_pow_clog hb.1 _, ?_⟩
  have h := Nat.mul_lt_mul_of_pos_right ha (lt_trans (by decide) hb.1)
  rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hh] at h
  exact h.trans_le (by nlinarith)

theorem aux_pos (p L : ℕ) : 0 < aux p L := by have := (aux_bounds p L).1; omega

theorem degree_bounds (p : ℕ) (hl : 0 < L) :
    0 < degree p L ∧ degree p L ≤ 18*(L+1)^2 := by
  refine ⟨Nat.mul_pos hl (Nat.totient_pos.mpr (aux_pos ..)),?_⟩
  have hx := (Nat.totient_le _).trans (aux_bounds p L).2.le
  unfold degree
  nlinarith [Nat.mul_le_mul_left L hx]

theorem order_dvd_one (ha : p.Coprime a) (hp : 0 < p) (h : a.totient ∣ D) :
    a ∣ p^D - 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ p^(a.totient*k) from Nat.pow_pos hp),pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient ha).symm.pow k

theorem prime_product {s : Finset ℕ} {z : ℕ}
    (h : ∀ q ∈ s, q.Prime ∧ q ∣ z) : (∏ q ∈ s, q) ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq]
    have hh := h q (mem_insert_self ..)
    have hc : q.Coprime (∏ r ∈ s, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply (Nat.coprime_primes hh.1 (h r (mem_insert_of_mem hr)).1).mpr
      exact fun he => hq (he ▸ hr)
    exact hc.mul_dvd_of_dvd_of_dvd hh.2 (ih fun _ hr => h _ (mem_insert_of_mem hr))

theorem order_dvd (hp : p.Prime) (L : ℕ) : order p L ∣ p^(degree p L) - 1 := by
  have hc : (aux p L).Coprime (goodPrimes p L) := by
    unfold aux
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have h := good hq
    apply (Nat.coprime_primes (base_prime p) h.1).mpr
    unfold base
    split <;> omega
  refine hc.mul_dvd_of_dvd_of_dvd (order_dvd_one
    ((base_coprime hp).pow_right _) hp.pos (dvd_mul_left _ _)) ?_
  apply prime_product
  intro q hq
  have h := good hq
  refine ⟨h.1,order_dvd_one ((Nat.coprime_primes hp h.1).mpr (Ne.symm h.2.2.2.2.2))
    hp.pos ?_⟩
  rw [Nat.totient_prime h.1]
  exact h.2.1.trans (dvd_mul_right _ _)

theorem supply_large {m S : ℕ} (hp : p.Prime) (hm : 6*p ≤ m) (hs : S ≤ m)
    (hL : m^4 < allPrimes L) : S < goodPrimes p L := by
  have hl := loss hp.pos L
  by_contra! h
  have hh := Nat.mul_le_mul hm (h.trans hs)
  have hp' : 1 ≤ m := by have := hp.two_le; omega
  have : m*m ≤ m^4 := by rw [← sq]; exact Nat.pow_le_pow_right hp' (by decide)
  omega

end BSV2.Supply

