import BSV2.RAMFlip

/-! Boolean swap networks for all residue planes at once. Masks are
generated for each pass and reused for all rows of that pass. -/
namespace BSV2.RAM.Tile
open Packed.Bits Planes
variable {j k i n b x y : ℕ}

def mask (j : ℕ) (f : Bool) : ℕ → ℕ
  | 0 => 0
  | r+1 => if r.testBit j = f then mask j f r ||| 2^r else mask j f r

theorem mask_lt (j : ℕ) (f : Bool) (n : ℕ) : mask j f n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
    have h : 2^r < 2^(r+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [mask]
    split
    · exact Nat.or_lt_two_pow (ih.trans h) h
    · exact ih.trans h

theorem mask_bit (j : ℕ) (f : Bool) (hi : i < n) :
    (mask j f n).testBit i = true ↔ i.testBit j = f := by
  induction n with
  | zero => omega
  | succ r ih =>
    rw [mask]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hm|rfl
    · split
      · simp only [Nat.testBit_or,Nat.testBit_two_pow,hm.ne',decide_false,Bool.or_false,ih hm]
      · exact ih hm
    · have ht := Nat.testBit_lt_two_pow (mask_lt j f i)
      split
      next h => simp [Nat.testBit_or,h]
      next h => simp [ht,h]

def shiftMate (j : ℕ) (f : Bool) (y : ℕ) := if f then y >>> 2^j else y <<< 2^j

def weave (j n : ℕ) (f : Bool) (x y : ℕ) :=
  (x &&& mask j f n) ||| (shiftMate j f y &&& mask j (!f) n)

theorem weave_lt (j n : ℕ) (f : Bool) (x y : ℕ) : weave j n f x y < 2^n :=
  Nat.or_lt_two_pow (Nat.and_le_right.trans_lt (mask_lt j f n))
    (Nat.and_le_right.trans_lt (mask_lt j (!f) n))

theorem shift_bit (hj : j < k) (i : Ix k) (a : ℕ) (f : Bool) (he : f ≠ bit i j) :
    (shiftMate j f y).testBit (a*2^k+i.val) = y.testBit (a*2^k+(flip j i).val) := by
  cases f with
  | false =>
    have hi : bit i j = true := by cases h : bit i j <;> simp_all
    have h := high hj i hi
    simp only [shiftMate,Bool.false_eq_true,ite_false,Nat.testBit_shiftLeft]
    rw [decide_eq_true (by omega : a*2^k+i.val ≥ 2^j),Bool.true_and,
      show a*2^k+i.val-2^j = a*2^k+(flip j i).val by omega]
  | true =>
    have hi : bit i j = false := by cases h : bit i j <;> simp_all
    have h := low hj i hi
    rw [shiftMate,ite_eq_left rfl,Nat.testBit_shiftRight,h]
    congr 1
    omega

theorem weave_rep [NeZero b] {v w : V b (2^k)} (hj : j < k) (f : Bool)
    (hv : Rep v x) (hw : Rep w y) :
    Rep (swapRow j f v w) (weave j (b*2^k) f x y) := by
  refine ⟨weave_lt ..,fun a i => ?_⟩
  have hi := i.isLt
  have hb := Nat.mul_le_mul_right (2^k) (show a.val+1 ≤ b from ZMod.val_lt a)
  rw [Nat.succ_mul] at hb
  have hn : a.val*2^k+i.val < b*2^k := by omega
  simp only [weave,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    mask_bit _ _ hn,index_bit hj,hv.2,swapRow]
  by_cases he : f = bit i j
  · rw [ite_eq_left he,← he]
    cases f <;> simp
  · have hne : bit i j = !f := by cases f <;> cases h : bit i j <;> simp_all
    rw [ite_eq_right he,shift_bit hj i _ f he,hw.2]
    simp [hne]

end BSV2.RAM.Tile
