import BSV2.BundlePrefix

/-! Data dependencies of the table recurrence, including proof of
existence and strict order of both earlier sources. -/
namespace BSV2.Bundle
open Finset Boundary
variable {n b v i p a P : ℕ}

def lower (v i : ℕ) := v/prime v (i+1)
def down (v i : ℕ) := if exponent v (i+1)=1 then i else i+1

theorem After.depth (h : After P p) (a : ℕ) :
    degree (P*p^a) = if a=0 then degree P else degree P + 1 := by
  by_cases ha : a=0
  · simp [ha]
  have hn : p ∉ P.primeFactors := fun hp => (h.next p hp).false
  rw [ite_eq_right ha,degree,(h.cut a).factors,Nat.primeFactors_prime_pow ha h.prime,
    union_singleton,card_insert_of_notMem hn]
  rfl

theorem exponent_pos (hi : i < degree v) : 0 < exponent v (i+1) :=
  factorization_pos (prime_next hi).1

theorem lower_bound (hv : 0 < v) (hi : i < degree v) : 0 < lower v i ∧ lower v i < v := by
  have hp := (part_after hi).prime
  have hd := (Nat.mem_primeFactors.mp (prime_next hi).1).2.1
  exact ⟨Nat.div_pos (Nat.le_of_dvd hv hd) hp.pos,Nat.div_lt_self hv hp.one_lt⟩

theorem lower_cut (hv : 0<v) (hi : i < degree v) (he : exponent v (i+1)=a+1) :
    Cut (lower v i) (part v i * prime v (i+1)^a) (rest v (i+1)) := by
  have hc := row_cut hv (i+1)
  have eq := hc.mul
  rw [part_step hi,he,pow_succ] at eq
  let p := prime v (i+1)
  have heq : part v i*p^a*rest v (i+1) = lower v i := by
    have hm := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (prime_next hi).1).2.1
    apply Nat.eq_of_mul_eq_mul_left (part_after hi).prime.pos
    refine Eq.trans ?_ hm.symm
    exact Eq.trans (by unfold p; ring) eq
  rw [← heq]
  have hd : part v i*p^a ∣ part v (i+1) := by
    rw [part_step hi,he]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  exact hc.restrict hd dvd_rfl

theorem lower_rows (hv : 0<v) (hi : i < degree v) (he : exponent v (i+1)=a+1) :
    down v i ≤ degree (lower v i) ∧
    part (lower v i) (down v i) = part v i*prime v (i+1)^a ∧
    rest (lower v i) (down v i) = rest v (i+1) := by
  have hc := lower_cut hv hi he
  have ht : degree (part v i*prime v (i+1)^a) = down v i := by
    rw [(part_after hi).depth,part_degree hv hi.le,down,he]
    split_ifs <;> omega
  rw [← ht]
  exact ⟨hc.depth,hc.take,hc.drop⟩

theorem down_le (hv : 0<v) (hi : i<degree v) : down v i ≤ degree (lower v i) :=
  (lower_rows hv hi (Nat.succ_pred_eq_of_pos (exponent_pos hi)).symm).1

def sourceValue (n : ℕ) (f : ℕ → ZMod b) (v i : ℕ) := prefixWord n (part v i) (rest v i) f

def give (b n v i w t : ℕ) := returns b n (part v i) (rest v i) w t

theorem source_step (n : ℕ) (f : ℕ → ZMod b) (hv : 0<v) (hi : i < degree v) :
    sourceValue n f v (i+1) = sourceValue n f (lower v i) (down v i) +
      sourceValue n f v i * base n ^ delta n (part v i) (exponent v (i+1)) := by
  obtain ⟨a,he⟩ := Nat.exists_eq_succ_of_ne_zero (exponent_pos hi).ne'
  obtain ⟨_,hp,hr⟩ := lower_rows hv hi he
  unfold sourceValue
  rw [hp,hr,part_step hi,rest_step hv hi,he,(part_after hi).binary]

theorem give_step (b n w t : ℕ) (hv : 0<v) (hi : i < degree v) :
    give b n v (i+1) w t =
      give b n (lower v i) (down v i) (w/base n^(span n (part v i)+1)) t + give b n v i w t := by
  obtain ⟨a,he⟩ := Nat.exists_eq_succ_of_ne_zero (exponent_pos hi).ne'
  obtain ⟨_,hp,hr⟩ := lower_rows hv hi he
  unfold give
  rw [hp,hr,part_step hi,rest_step hv hi,he,(part_after hi).transpose]

end BSV2.Bundle
