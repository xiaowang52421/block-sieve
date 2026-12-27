import BSV2.BundleRoot

/-! The i-th factor row suffices to decode digit i from a mixed-radix
index. Partial products remain divisors even for a truncated digit scan. -/
namespace BSV2.Bundle
open Finset BlockSieve.Digits ArithmeticFunction Mixed Boundary
variable {v k i p a P U j d : ℕ}

theorem value_append (xs ys : Axes) (k : ℕ) :
    value (xs++ys) k = value xs k * value ys (k/volume xs) := by
  induction xs generalizing k with
  | nil => simp [value,volume,radices]
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    rw [List.cons_append,value,value,volume_cons,ih,Nat.div_div_eq_div_mul,Nat.mul_assoc]

def pick (v i k : ℕ) := value (axes (part v i)) k
def digit (v i k : ℕ) := k / tau (part v i) % (exponent v (i+1)+1)

theorem pick_zero (v k : ℕ) : pick v 0 k = 1 := by simp [pick,part_zero,axes,value]

theorem digit_le (v i k : ℕ) : digit v i k ≤ exponent v (i+1) :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem axes_power (hp : p.Prime) (ha : 0<a) : axes (p^a) = [(p,a+1)] := by
  simp [axes,Nat.primeFactors_prime_pow ha.ne' hp,hp.factorization_pow]

theorem pick_step (hi : i < degree v) (k : ℕ) :
    pick v (i+1) k = pick v i k * prime v (i+1)^digit v i k := by
  have hh := part_after hi
  rw [pick,part_step hi,(hh.cut _).axes_eq,axes_power hh.prime (exponent_pos hi),value_append,
    volume_eq hh.positive,value,value,Nat.mul_one]
  rfl

theorem pick_mem (hi : i ≤ degree v) (k : ℕ) : pick v i k ∈ (part v i).divisors := by
  induction i with
  | zero => simp [pick_zero,part_zero]
  | succ i ih =>
    rw [pick_step hi,part_step hi]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors (ih (by omega)))
      (Nat.pow_dvd_pow _ (digit_le v i k)),
      (Nat.mul_pos (prefix_pos ..) (Nat.pow_pos (part_after hi).prime.pos)).ne'⟩

theorem pick_le (hv : 0<v) (hi : i ≤ degree v) (k : ℕ) : pick v i k ≤ v :=
  (Nat.le_of_dvd (prefix_pos ..) (Nat.dvd_of_mem_divisors (pick_mem hi k))).trans
    (RAM.Factors.prefix_le hv _)

theorem degree_pick (hi : i < degree v) (k : ℕ) :
    cardFactors (pick v (i+1) k) = cardFactors (pick v i k) + digit v i k := by
  have hp := (part_after hi).prime
  rw [pick_step hi,cardFactors_mul (Nat.pos_of_mem_divisors (pick_mem hi.le k)).ne'
    (pow_ne_zero _ hp.ne_zero),cardFactors_pow,cardFactors_apply_prime hp,Nat.mul_one]

theorem degree_le_self (hv : 0<v) : cardFactors v ≤ v := by
  have he := Nat.lt_two_pow_self.le.trans (omega_power hv)
  rwa [bigOmega_eq,← cardFactors_apply] at he

theorem last_pick (hv : 0<v) (k : ℕ) : pick v (degree v) k = value (axes v) k := by
  rw [pick,part_full hv]

theorem Cut.pick_tail (h : Cut v P U) (hk : k<tau U) :
    pick v (degree v) (k*tau P) = value (axes U) k := by
  have he : k < volume (axes U) := (volume_eq h.right).symm ▸ hk
  have hc := value_mem h.right he
  have hd := Nat.one_mem_divisors.mpr h.left.ne'
  have hh := h.index_eq hd hc
  rw [Nat.mul_one,index_value (valid_axes U) he,
    index_empty (P:=P) (d:=1) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one),
    Nat.add_zero] at hh
  have hm := h.member hd hc
  rw [Nat.mul_one] at hm
  rw [last_pick h.pos,← hh,value_index hm]

end BSV2.Bundle
