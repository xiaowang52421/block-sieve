import BSV2.Replay
import BSV2.BoundaryTiles

/-! The word-tile transpose used both at the frequencies and on short products.
One read from a precomputed two-word table per output row per bit level.
-/
namespace BSV2.Packed
open Boundary
variable {e b h : ℕ}

namespace Bits
abbrev Ix (e : ℕ) := Fin (2^e)

def bit (x : Ix e) (k : ℕ) := x.val.testBit k

def flip (k : ℕ) (x : Ix e) : Ix e :=
  ⟨(x.val ^^^ 2^k)%2^e,Nat.mod_lt _ (by positivity)⟩
def mix (k : ℕ) (x y : Ix e) : Ix e :=
  ⟨(2^k*(x.val/2^k)+y.val%2^k)%2^e,Nat.mod_lt _ (by positivity)⟩

theorem ext {x y : Ix e} (h : ∀ i < e, bit x i = bit y i) : x=y := by
  apply Fin.ext
  rw [← Nat.mod_eq_of_lt x.isLt,← Nat.mod_eq_of_lt y.isLt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases hi : i < e
  · simp only [hi,decide_true,Bool.true_and]
    exact h _ hi
  · simp [hi]

theorem bit_flip {i : ℕ} (k : ℕ) (x : Ix e) (hi : i < e) :
    bit (flip k x) i = (bit x i ^^ decide (k=i)) := by
  simp [bit,flip,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow,hi]

theorem bit_mix {i : ℕ} (k : ℕ) (x y : Ix e) (hi : i < e) :
    bit (mix k x y) i = if i < k then bit y i else bit x i := by
  unfold mix bit
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)),
    Nat.testBit_mod_two_pow]
  by_cases h : i < k
  · simp [h,hi]
  · have he : (x.val/2^k).testBit (i-k) = x.val.testBit i := by
      rw [← Nat.testBit_add, Nat.sub_add_cancel (not_lt.mp h)]
    simp [h,hi,he]

theorem first (x y : Ix e) : mix 0 x y = x :=
  ext (fun _ hi => by simp [bit_mix _ _ _ hi])

theorem last (x y : Ix e) : mix e x y = y :=
  ext (fun _ hi => by rw [bit_mix _ _ _ hi,ite_eq_left hi])

theorem keep (k : ℕ) (x y : Ix e) (h : bit x k = bit y k) :
    mix k x y = mix (k+1) x y := by
  apply ext
  intro i hi
  rw [bit_mix _ _ _ hi,bit_mix _ _ _ hi]
  by_cases he : i=k
  · subst i; simp [h]
  · split_ifs <;> first | rfl | omega

theorem move (k : ℕ) (x y : Ix e) (h : bit x k ≠ bit y k) :
    mix k (flip k x) (flip k y) = mix (k+1) x y := by
  apply ext
  intro i hi
  rw [bit_mix _ _ _ hi,bit_mix _ _ _ hi,bit_flip _ _ hi,bit_flip _ _ hi]
  by_cases he : k=i
  · subst i
    simp
    cases hx : bit x k <;> cases hy : bit y k <;> simp_all
  · simp only [he, decide_false,Bool.xor_false]
    split_ifs <;> first | rfl | omega

variable {A : Type}

def swapRow (k : ℕ) (flag : Bool) (x y : Ix e → A) (j : Ix e) :=
  if flag = bit j k then x j else y (flip k j)

def round (k : ℕ) (M : Ix e → Ix e → A) (i : Ix e) :=
  swapRow k (bit i k) (M i) (M (flip k i))

def iterate (M : Ix e → Ix e → A) : ℕ → Ix e → Ix e → A
  | 0 => M
  | k+1 => round k (iterate M k)

theorem invariant (M : Ix e → Ix e → A) (k : ℕ) (i j : Ix e) :
    iterate M k i j = M (mix k i j) (mix k j i) := by
  induction k generalizing i j with
  | zero => simp [iterate,first]
  | succ k ih =>
    rw [iterate,round,swapRow]
    split
    next he => rw [ih,keep k i j he,keep k j i he.symm]
    next he => rw [ih,move k i j he,move k j i (Ne.symm he)]

theorem transposed (M : Ix e → Ix e → A) (i j : Ix e) :
    iterate M e i j = M j i := by rw [invariant,last,last]

end Bits

def swaps (b h k : ℕ) (flag : Bool) :=
  cache (decodePair b h) (fun z => Word.pack (Bits.swapRow k flag z.1 z.2))

def swapWord (k : ℕ) (flag : Bool) (x y : Block b h) : Block b h :=
  fetch (swaps b h k flag) (cache_size ..) x y

theorem swapWord_spec (k : ℕ) (flag : Bool) (x y : Slice b h) :
    swapWord k flag (Word.pack x) (Word.pack y) = Word.pack (Bits.swapRow k flag x y) :=
  pair_lookup b h (fun z => Word.pack (Bits.swapRow k flag z.1 z.2)) (x,y)

def sweep (k : ℕ) (M : Lane b h → Block b h) (i : Lane b h) :=
  swapWord k (Bits.bit i k) (M i) (M (Bits.flip k i))

def sweeps (M : Lane b h → Block b h) : ℕ → Lane b h → Block b h
  | 0 => M
  | k+1 => sweep k (sweeps M k)

theorem sweeps_spec (M : Lane b h → Slice b h) (k : ℕ) (i : Lane b h) :
    sweeps (fun i => Word.pack (M i)) k i = Word.pack (Bits.iterate M k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    erw [sweeps,sweep,ih,ih,swapWord_spec]
    rfl

theorem tile_transpose (M : Lane b h → Slice b h) (i : Lane b h) :
    sweeps (fun i => Word.pack (M i)) (laneExp b h) i = Word.pack (fun j => M j i) := by
  rw [sweeps_spec]
  exact congrArg Word.pack (funext (fun j => Bits.transposed M i j))

def tileReads (b h : ℕ) := ∑ _ ∈ Finset.range (laneExp b h), Fintype.card (Lane b h)

theorem tileReads_eq (b h : ℕ) : tileReads b h = laneExp b h * lanes b h := by
  simp [tileReads,Lane]

end BSV2.Packed

