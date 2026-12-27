import BSV2.RAMRules

/-! A sparse, initially zero address space on an arbitrary physical memory. Each write allocates one record. At bit i it retains a pointer to the old subtree on the side opposite to the inserted key. Record zero represents an empty subtree. -/
namespace BSV2.RAM.Directory
open Trace

def block (w t j : ℕ) := t+1+j*(w+2)
def bit (x i : ℕ) := (x >>> i) % 2

def child (w t : ℕ) (m : Mem) (j i b : ℕ) :=
  if bit (m (block w t j)) i = b then j else m (block w t j+2+i)

def walk (w t : ℕ) (m : Mem) (x : ℕ) : ℕ → ℕ
  | 0 => m t
  | i+1 => child w t m (walk w t m x i) i (bit x i)

def other (w t : ℕ) (m : Mem) (x i : ℕ) :=
  child w t m (walk w t m x i) i (1-bit x i)

def readAt (w t : ℕ) (m : Mem) (x : ℕ) :=
  m (block w t (walk w t m x w)+1)

structure Layout (B w t n : ℕ) (m : Mem) : Prop where
  head : m t = n
  key : ∀ j ≤ n, m (block w t j) ≤ B
  value : ∀ j ≤ n, m (block w t j+1) ≤ B
  link : ∀ j ≤ n, ∀ i < w, m (block w t j+2+i) ≤ n

structure State (B w t n : ℕ) (z v m : Mem) : Prop extends Layout B w t n m where
  reads : ∀ x ≤ B, readAt w t m x = v x
  keeps : ∀ a, a < t ∨ block w t (n+1) ≤ a → m a = z a

structure Appended (w t n x y : ℕ) (m m' : Mem) : Prop where
  head : m' t = n+1
  key : m' (block w t (n+1)) = x
  value : m' (block w t (n+1)+1) = y
  link : ∀ i < w, m' (block w t (n+1)+2+i) = other w t m x i
  keep : ∀ a, a ≠ t → (a < block w t (n+1) ∨ block w t (n+2) ≤ a) → m' a = m a

structure Room (B w t T P : ℕ) : Prop where
  bits : B < 2^w
  word : B ≤ P
  four : 4 ≤ P
  count : T ≤ P
  width : w+2 ≤ P
  space : block w t (T+1) ≤ P

def fee (w : ℕ) := 1000*(w+1)^2

structure Header (d w t : ℕ) (s : Mem) : Prop where
  width : s d = w
  base : s (d+1) = t

structure Env (d w t : ℕ) (s r : Mem) : Prop extends Header d w t r where
  low : ∀ i < d, r i = s i
  high : ∀ i, d ≤ i → s i = 0

variable {d w t T B P i j n : ℕ} {m s r : Mem}

theorem block_succ (w t j : ℕ) : block w t (j+1) = block w t j + 2 + w := by
  unfold block
  rw [Nat.succ_mul]
  omega

theorem block_mono (w t : ℕ) : Monotone (block w t) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem base_lt_block (w t j : ℕ) : t < block w t j :=
  (Nat.lt_succ_self _).trans_le (Nat.le_add_right ..)

theorem Header.push (h : Header d w t s) (x : ℕ) :
    Header (d+1) w t (RAM.push s x) := ⟨h.width,h.base⟩

theorem Env.push (h : Env d w t s r) (x : ℕ) :
    Env (d+1) w t (RAM.push s x) (RAM.push r x) := by
  refine ⟨h.toHeader.push x,?_,?_⟩
  · rintro (_|i) hi
    · rfl
    · exact h.low i (Nat.lt_of_succ_lt_succ hi)
  · rintro (_|i) hi
    · omega
    · exact h.high i (Nat.le_of_succ_le_succ hi)

theorem Layout.child_le (h : Layout B w t n m) (hj : j ≤ n) (hi : i < w) (v : ℕ) :
    child w t m j i v ≤ n := by
  unfold child
  split
  · exact hj
  · exact h.link j hj i hi

theorem Layout.walk_le (h : Layout B w t n m) (x : ℕ) (hi : i ≤ w) :
    walk w t m x i ≤ n := by
  induction i with
  | zero => exact h.head.le
  | succ i ih => exact h.child_le (ih (by omega)) hi _

theorem Layout.other_le (h : Layout B w t n m) (x : ℕ) (hi : i < w) :
    other w t m x i ≤ n :=
  h.child_le (h.walk_le x hi.le) hi _

end BSV2.RAM.Directory
