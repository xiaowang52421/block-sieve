import BSV2.RAMPowerRows

/-! Time for the nested loops includes every empty row and the cost
of recomputing each capped power by repeated multiplication. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {n hi lo W p a : ℕ}

def hits (lo hi n p : ℕ) :=
  ∑ i ∈ range (powers n p), visits lo hi (capped n p (i+1))
def allHits (lo hi n : ℕ) := ∑ p ∈ n.sqrt.primesLE, hits lo hi n p

theorem shifted_sum (M : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range M, f (i+1)) = ∑ a ∈ Icc 1 M, f a := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ,sum_Icc_succ_top (by omega),ih]

theorem raw_split (n W d : ℕ) :
    rawVisitsAt n n.sqrt W d = visits (n-W) n d + visits 0 n.sqrt d := by
  have h : Icc 1 n.sqrt = Ioc 0 n.sqrt := by ext; simp; omega
  rw [rawVisitsAt,h,interval_multiple_card _ _ _ (Nat.sub_le ..),interval_multiple_card _ _ _
    (Nat.zero_le _)]
  rfl

theorem cap_zero {d : ℕ} (hd : n < d) (hu : hi ≤ n) :
    visits lo hi (min (n+1) d) = 0 := by
  rw [visits,Nat.div_eq_of_lt (show hi < min (n+1) d by omega),Nat.zero_sub]

theorem paired_hits (hh : 2 ≤ H n) (p W : ℕ) :
    hits (n-W) n n p + hits 0 n.sqrt n p ≤
      ∑ a ∈ Icc 1 (2*H n), if p^a ≤ n then rawVisitsAt n n.sqrt W (p^a) else 0 := by
  have h : powers n p ≤ 2*H n := by unfold powers; split <;> omega
  unfold hits
  rw [← sum_add_distrib,shifted_sum _ (fun a =>
    visits (n-W) n (capped n p a) + visits 0 n.sqrt (capped n p a))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    (by intros; exact Nat.zero_le _))
  refine sum_le_sum fun a _ => ?_
  split
  next ha =>
    simp only [capped,min_eq_right (ha.trans (Nat.le_succ _)),raw_split]
    exact le_rfl
  next ha =>
    rw [capped,cap_zero (not_le.mp ha) (le_refl n),
      cap_zero (not_le.mp ha) (Nat.sqrt_le_self n)]

theorem hits_le (hw : n.sqrt ≤ W) (hh : 2048 ≤ H n) :
    allHits (n-W) n n + allHits 0 n.sqrt n ≤ 21*W*ell n := by
  unfold allHits
  rw [← sum_add_distrib]
  refine le_trans ?_ (sieveVisits_le (n:=n) (ell:=ell n) rfl rfl rfl hw hh)
  rw [sieveVisits,powerPairs,sum_filter,sum_product]
  exact sum_le_sum fun p _ => paired_hits (by omega : 2 ≤ H n) p W

theorem square_budget (hh : 2048 ≤ H n) :
    ∑ p ∈ n.sqrt.primesLE, (powers n p)^2 ≤ 13*n.sqrt := by
  have hs : H n ^ 2 ≤ n.sqrt.sqrt := by
    rw [Nat.le_sqrt,← sq,← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < H n) (by decide : 2*2 ≤ 128)).trans
      (height_128_le rfl hh)
  have hsmall : (n.sqrt.primesLE.filter fun p => p*p ≤ n.sqrt) ⊆ n.sqrt.sqrt.primesLE := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr h,(Nat.mem_primesLE.mp hp).2⟩
  have hc := (card_le_card hsmall).trans (prime_count_le n.sqrt.sqrt)
  have h₁ := (Nat.mul_le_mul hc hs).trans (Nat.sqrt_le n.sqrt)
  calc
    _ ≤ ∑ p ∈ n.sqrt.primesLE, (9+if p*p ≤ n.sqrt then 4*(H n)^2 else 0) := by
      refine sum_le_sum fun p _ => ?_
      unfold powers
      split <;> nlinarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      nlinarith only [h₁,prime_count_le n.sqrt]

end BSV2.RAM.Sieve
