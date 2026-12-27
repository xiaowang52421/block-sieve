import BSV2.BundleProduct

/-! Encode arbitrary values at the complementary divisor slots of a packet. -/
namespace BSV2.Bundle
open Finset Mixed ArithmeticFunction Radix BlockSieve.Digits
open Boundary (tau tau_pos)
variable {n b v P U d e : ℕ}

def vectorWord (n P : ℕ) (Y : ℕ → ZMod b) : ℕ :=
  sparse (base n) P.divisors (fun d => (Y d).val) (fun d => slot n P (P/d))

theorem slot_index (hm : 2*cardFactors P < step n) (hd : d ∈ P.divisors) :
    slot n P d / step n = index (axes P) d := by
  have hh := omega_le hd
  rw [slot, Nat.add_comm (step n * index (axes P) d), Nat.add_mul_div_left _ _ (step_pos n),
    Nat.div_eq_of_lt (by omega : cardFactors d < step n), Nat.zero_add]

theorem slot_inj (hm : 2*cardFactors P < step n) (hd : d ∈ P.divisors)
    (he : e ∈ P.divisors) (h : slot n P d = slot n P e) : d=e := by
  apply index_injective hd he
  simpa only [slot_index hm hd, slot_index hm he] using congrArg (· / step n) h

theorem vector_slot_inj (hm : 2*cardFactors P < step n) (hd : d ∈ P.divisors)
    (he : e ∈ P.divisors) (h : slot n P (P/d) = slot n P (P/e)) : d=e := by
  have hh := slot_inj hm (dual_divisor hd) (dual_divisor he) h
  simpa only [Nat.div_div_self (Nat.dvd_of_mem_divisors hd)
    (Nat.mem_divisors.mp hd).2,
    Nat.div_div_self (Nat.dvd_of_mem_divisors he) (Nat.mem_divisors.mp he).2] using
    congrArg (fun z => P/z) hh

theorem vectorWord_ok (l : Large n b) (o : Ordinary n v) (h : Cut v P U)
    (hp : tau P ≤ cap n) (Y : ℕ → ZMod b) :
    Clean (base n) b (slots n) (vectorWord n P Y) ∧
    ∀ d ∈ P.divisors, readBack b n P d (vectorWord n P Y) = Y d := by
  let : NeZero b := ⟨by have := l.positive; omega⟩
  have hP : P ∈ v.divisors := Nat.mem_divisors.mpr
    ⟨⟨U,h.mul.symm⟩,h.pos.ne'⟩
  have hm := (Nat.mul_le_mul_left 2 (omega_le hP)).trans_lt o.gap
  have ht : tau P ≤ H n^30 :=
    (Nat.le_mul_of_pos_right _ (tau_pos h.right)).trans (h.tau_eq.ge.trans o.count)
  have hw : (∑ d ∈ P.divisors, (Y d).val) < safe n :=
    (l.weight ht _ (fun d _ => (ZMod.val_lt (Y d)).le)).trans_lt
      ((Nat.pow_le_pow_right (height_pos n) (by decide : 31≤62)).trans_lt l.strict)
  have he : ∀ d ∈ P.divisors, slot n P (P/d) < slots n := by
    intro d hd
    exact (slot_lt hm (dual_divisor hd)).trans_le (Nat.mul_le_mul_left _ hp)
  have hbase := safe_room n
  have hr := base_pos n
  have hw' : (∑ d ∈ P.divisors, (Y d).val) < base n := by omega
  have hdigit (i : ℕ) : atDigit (base n) (vectorWord n P Y) i =
      ∑ d ∈ P.divisors, if slot n P (P/d)=i then (Y d).val else 0 :=
    sparse_digit hbase hw _ i
  refine ⟨⟨sparse_lt l.slots_pos hr hw' he,?_⟩,?_⟩
  · intro i
    rw [hdigit]
    by_cases hi : ∃ d ∈ P.divisors, slot n P (P/d) = i
    · obtain ⟨d,hd,heq⟩ := hi
      rw [sum_eq_single_of_mem d hd]
      · simp only [heq, ↓reduceIte]
        exact ZMod.val_lt _
      · intro e he hne
        rw [ite_eq_right]
        intro he'
        exact hne (vector_slot_inj hm he hd (he'.trans heq.symm))
    · rw [sum_eq_zero]
      · have hb := l.positive; omega
      · intro d hd
        rw [ite_eq_right]
        exact fun hh => hi ⟨d,hd,hh⟩
  · intro d hd
    unfold readBack
    rw [hdigit, sum_eq_single_of_mem d hd]
    · rw [ite_eq_left rfl, ZMod.natCast_zmod_val]
    · intro e he hne
      rw [ite_eq_right]
      exact fun heq => hne (vector_slot_inj hm he hd heq)

theorem vector_encode (l : Large n b) (o : Ordinary n v) (h : Cut v P U)
    (hp : tau P ≤ cap n) (Y : ℕ → ZMod b) :
    ∃ x : ℕ, Clean (base n) b (slots n) x ∧ x < limit n ∧
      ∀ d ∈ P.divisors, readBack b n P d x = Y d := by
  have hh := vectorWord_ok l o h hp Y
  exact ⟨vectorWord n P Y, hh.1, hh.1.1, hh.2⟩

end BSV2.Bundle


