import BSV2.DirectoryBasic

/-! The path copied into a fresh record preserves all other low-bit paths. -/
namespace BSV2.RAM.Directory
open Trace
noncomputable section
variable {B w t n x y : ℕ} {m m' : Mem}

theorem bit_lt_two (x i : ℕ) : bit x i < 2 := Nat.mod_lt _ (by decide)

theorem bit_flip {q x i : ℕ} (h : bit q i ≠ bit x i) :
    bit q i = 1-bit x i := by
  have := bit_lt_two q i
  have := bit_lt_two x i
  omega

theorem eq_of_bits {q x w : ℕ} (hq : q < 2^w) (hx : x < 2^w)
    (h : ∀ i < w, bit q i = bit x i) : q = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have he : q / 2^i % 2 = x / 2^i % 2 := by
      simpa only [bit,Nat.shiftRight_eq_div_pow] using h i hi
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using
      congrArg (fun a : ℕ => decide (a=1)) he
  · have hq' : q < 2^i := hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hx' : x < 2^i := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hq',
      Nat.div_eq_of_lt hx']

theorem walk_congr_bits (q x : ℕ) (i : ℕ)
    (h : ∀ k < i, bit q k = bit x k) : walk w t m q i = walk w t m x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [walk,ih (fun k hk => h k (by omega)),h i (by omega)]

theorem Appended.old (ha : Appended w t n x y m m') {a : ℕ}
    (ht : t < a) (hb : a < block w t (n+1)) : m' a = m a :=
  ha.keep a (by omega) (Or.inl hb)

theorem Appended.oldChild (ha : Appended w t n x y m m')
    {j i : ℕ} (hj : j ≤ n) (hi : i < w) (b : ℕ) :
    child w t m' j i b = child w t m j i b := by
  have hl := block_mono w t (Nat.succ_le_succ hj)
  rw [block_succ w t j] at hl
  change block w t j + 2 + w ≤ block w t (n+1) at hl
  have h₁ : block w t j+2+i < block w t (n+1) := by omega
  have h₀ : block w t j < block w t (n+1) := by omega
  have ht := base_lt_block w t j
  have e₀ := ha.old ht h₀
  have e₁ := ha.old (show t < block w t j+2+i by omega) h₁
  simp only [child,e₀,e₁]

theorem Appended.walk_append (ha : Appended w t n x y m m') (hs : Layout B w t n m)
    (q i : ℕ) (hi : i ≤ w) :
    walk w t m' q i =
      if (∀ k < i, bit q k = bit x k) then n+1 else walk w t m q i := by
  classical
  induction i with
  | zero => simp only [walk,ha.head,not_lt_zero,false_implies,forall_const,ite_true]
  | succ i ih =>
    have hiw : i < w := by omega
    by_cases hp : ∀ k < i, bit q k = bit x k
    · have hw : walk w t m' q i = n+1 := by
        rw [ih (by omega),ite_eq_left hp]
      by_cases hb : bit q i = bit x i
      · have hp' : ∀ k < i+1, bit q k = bit x k := by
          intro k hk
          rcases Nat.lt_or_eq_of_le (show k ≤ i by omega) with h|rfl
          · exact hp k h
          · exact hb
        rw [walk,hw,ite_eq_left hp']
        simp only [child,ha.key,hb,↓reduceIte]
      · have hp' : ¬ ∀ k < i+1, bit q k = bit x k := fun h => hb (h i (by omega))
        rw [walk,hw,ite_eq_right hp']
        change child w t m' (n+1) i (bit q i) =
          child w t m (walk w t m q i) i (bit q i)
        have he : child w t m' (n+1) i (bit q i) = other w t m x i := by
          simp only [child,ha.key,Ne.symm hb,↓reduceIte,ha.link i hiw]
        rw [he]
        unfold other
        rw [walk_congr_bits (w:=w) (t:=t) (m:=m) q x i hp,bit_flip hb]
    · have hp' : ¬ ∀ k < i+1, bit q k = bit x k := fun h => hp (fun k hk => h k (by omega))
      have hw : walk w t m' q i = walk w t m q i := by
        rw [ih (by omega),ite_eq_right hp]
      rw [walk,hw,ite_eq_right hp']
      change child w t m' (walk w t m q i) i (bit q i) =
        child w t m (walk w t m q i) i (bit q i)
      exact ha.oldChild (hs.walk_le q (by omega)) hiw _

end
end BSV2.RAM.Directory
