import BSV2.BundleLoad

namespace BSV2.Bundle
open Finset Mixed BlockSieve.Digits ArithmeticFunction
open Boundary (tau tau_pos)
variable {n b v k d : ℕ}

theorem packet_row_digit [NeZero b] (l : Large n b) (o : BSV2.RAM.Packets.Regular n v)
    (hk : k < rootCount n v) (hd : d ∈ (front n v).divisors) (F : ℕ → ZMod b) :
    row n v (front n v) F k < limit n ∧
      Radix.atDigit (base n) (row n v (front n v) F k)
        (cardFactors (root n v k) + slot n (front n v) d) = (F (root n v k*d)).val := by
  let P := front n v
  let U := suffixPart n v
  have h : Cut v P U := front_cut n o.pos
  have hc : root n v k ∈ U.divisors := root_mem o.pos hk
  have hf : tau P ≤ H n^30 := by
    calc
      _ ≤ tau P * tau U := Nat.le_mul_of_pos_right _ (tau_pos h.right)
      _ = tau v := h.tau_eq.symm
      _ ≤ _ := o.count
  have hw : (∑ x ∈ P.divisors, (F (root n v k*x)).val) < safe n :=
    (l.weight hf _ (fun _ _ => (ZMod.val_lt _).le)).trans_lt
      ((Nat.pow_le_pow_right (height_pos n) (by decide : 31 ≤ 62)).trans_lt l.strict)
  have hg : 2*cardFactors P < step n := by
    have hh := cardFactors_mul h.left.ne' h.right.ne'
    rw [h.mul] at hh
    have ho := o.gap
    omega
  have h1 : slot n P 1 = 0 := by
    rw [slot,index_empty (fun _ hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one)]
    simp
  have hslot (j : ℕ) (hj : j ∈ P.divisors) (he : slot n P j = slot n P d) : j=d := by
    have h1m : 1 ∈ P.divisors := Nat.one_mem_divisors.mpr h.left.ne'
    have ht : slot n P j + slot n P 1 = slot n P d := by simpa only [h1, Nat.add_zero] using he
    simpa only [Nat.mul_one] using (slot_eq hg hj h1m hd).mp ht
  refine ⟨row_bound l o.toOrdinary F k, ?_⟩
  have hr := h.row_at o.gap F hc
  rw [root_index o.pos hk] at hr
  rw [hr, Radix.at_mul _ (base_pos n) (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  rw [prefixWord, Radix.sparse_digit (safe_room n) hw]
  rw [sum_eq_single_of_mem d hd]
  · change (if slot n P d = slot n P d then (F (root n v k*d)).val else 0) = _
    simp only [eq_self,ite_true]
  · intro j hj hjd
    exact ite_eq_right (fun he => hjd (hslot j hj he))

theorem packet_row_digit_small [NeZero b] (l : Large n b) (o : BSV2.RAM.Packets.Regular n v)
    (hk : k < rootCount n v) (hd : d ∈ (front n v).divisors) (F : ℕ → ZMod b)
    (hf : SmallInput n F) (hx : n.sqrt < root n v k*d) :
    Radix.atDigit (base n) (row n v (front n v) F k)
      (cardFactors (root n v k) + slot n (front n v) d) = 0 := by
  rw [(packet_row_digit l o hk hd F).2, hf _ hx, ZMod.val_zero]

end BSV2.Bundle




