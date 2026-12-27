import BSV2.AppendixPlan

/-!
A coefficient-free replacement for the rational weighted polynomial on
label distances. Enlarge the equal-position set by T copies, with l T = 1
modulo p^(ν+1+a), and choose a of the resulting positions. On multiples of
l the count reduces to the required Kronecker delta in the base ring.
-/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {p l ν a n k T : ℕ}

theorem choose_divisible (hp : p.Prime)
    (h : p^(ν+1+a) ∣ n) (hk : 1 ≤ k) (ha : k ≤ a) :
    p^(ν+1) ∣ n.choose k := by
  by_cases hn : n.choose k = 0
  · rw [hn]; exact dvd_zero _
  have hi : p^(ν+1+a) ∣ n.choose k * k := by
    have h1 := Nat.choose_mul (n:=n) (k:=k) (s:=1) hk
    rw [Nat.choose_one_right,Nat.choose_one_right] at h1
    rw [h1]
    exact dvd_mul_of_dvd_left h _
  have h0 : k ≠ 0 := Nat.ne_of_gt hk
  have h2 : k.factorization p ≤ a := by
    have hm : p^(k.factorization p) ≤ k :=
      Nat.le_of_dvd hk ((hp.pow_dvd_iff_le_factorization h0).mpr le_rfl)
    have ht : k < p^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k)
    exact ((Nat.pow_lt_pow_iff_right hp.one_lt).mp (hm.trans_lt ht)).le.trans ha
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn h0),Nat.factorization_mul hn h0,
      Finsupp.add_apply] at hi
  exact (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)

theorem choose_zero (hp : p.Prime) (hc : (p:K)^(ν+1) = 0)
    (h : p^(ν+1+a) ∣ n) (hk : 1 ≤ k) (ha : k ≤ a) :
    (n.choose k:K) = 0 := by
  obtain ⟨t,ht⟩ := choose_divisible hp h hk ha
  rw [ht,Nat.cast_mul,Nat.cast_pow,hc,zero_mul]

theorem choose_periodic (hp : p.Prime) (hc : (p:K)^(ν+1) = 0)
    (h : p^(ν+1+a) ∣ n) (j : ℕ) :
    ((j+n).choose a:K) = (j.choose a:K) := by
  rw [Nat.add_choose_eq,Nat.cast_sum,sum_eq_single_of_mem (a,0) (mem_antidiagonal.mpr (by simp))]
  · simp
  · rintro ⟨x,y⟩ hxy hne
    have he : x+y = a := mem_antidiagonal.mp hxy
    have hy : 1 ≤ y := by
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp only [Nat.cast_mul,choose_zero hp hc h hy (show y ≤ a by omega),mul_zero]

theorem multiplicity_exists (hp : p.Prime) (hpl : p.Coprime l) (ν a : ℕ) :
    ∃ T, T < p^(ν+1+a) ∧ l*T % p^(ν+1+a) = 1 :=
  Nat.exists_mul_mod_eq_one_of_coprime (hpl.symm.pow_right _)
    (Nat.one_lt_pow (by omega) hp.one_lt)

theorem choose_multiple (hp : p.Prime) (hc : (p:K)^(ν+1)=0)
    (ht : l*T % p^(ν+1+a) = 1) (j : ℕ) :
    ((l*j*T).choose a:K) = (j.choose a:K) := by
  let n := p^(ν+1+a)
  have hd : l*T = 1+n*(l*T/n) := by
    rw [← (show l*T%n=1 from ht),Nat.mod_add_div]
  rw [mul_right_comm l j T,hd,add_mul,one_mul,mul_assoc]
  exact choose_periodic hp hc (dvd_mul_right n _) _

theorem equality_on_multiples (hp : p.Prime) (hc : (p:K)^(ν+1)=0)
    (hl : 0 < l) (ht : l*T % p^(ν+1+a) = 1) (hn : n ≤ l*a)
    (hd : l ∣ n) :
    ((n*T).choose a:K) = if n=l*a then 1 else 0 := by
  obtain ⟨j,rfl⟩ := hd
  rw [choose_multiple hp hc ht]
  have hj := Nat.le_of_mul_le_mul_left hn hl
  rcases Nat.eq_or_lt_of_le hj with rfl|hj
  · simp
  · rw [ite_eq_right (Nat.mul_lt_mul_of_pos_left hj hl).ne,
        Nat.choose_eq_zero_of_lt hj,Nat.cast_zero]

end BSV2.Appendix
