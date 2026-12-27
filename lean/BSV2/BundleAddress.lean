import BSV2.BundleWalk

/-! Sparse addressing of prefix rows. The logical key is the integer
and its prefix rank. Every legal key is below the allocated span. -/
namespace BSV2.RAM.Prefix
open BSV2.Bundle
open Boundary (tau)
variable {n b d a f v u i j B z r : ℕ} {m s : Mem}

def capacity (n : ℕ) := (n+1)*(n+1)
def key (n v i : ℕ) := v*(n+1)+i
def location (a n v i : ℕ) := a+key n v i
def Legal (n v i : ℕ) := v ∈ initial n.sqrt ∧ i ≤ degree v

theorem Legal.pos (h : Legal n v i) : 0<v := (mem_initial.mp h.1).1
theorem Legal.le (h : Legal n v i) : v ≤ n := (mem_initial.mp h.1).2.trans (Nat.sqrt_le_self _)
theorem Legal.depth (h : Legal n v i) : degree v ≤ v := Factors.card_le h.pos
theorem Legal.level (h : Legal n v i) : i ≤ n := (h.2.trans h.depth).trans h.le

theorem key_step (hv : v<u) (hi : i ≤ n) : key n v i < key n u j := by
  have h := Nat.mul_le_mul_right (n+1) hv
  rw [Nat.succ_mul] at h
  unfold key
  omega

theorem Legal.inside (h : Legal n v i) : key n v i < capacity n :=
  key_step (j:=0) (Nat.lt_succ_of_le h.le) h.level

theorem Legal.location (h : Legal n v i) (a : ℕ) :
    a ≤ Prefix.location a n v i ∧ Prefix.location a n v i < a+capacity n :=
  ⟨Nat.le_add_right ..,Nat.add_lt_add_left h.inside a⟩

theorem key_inj (h : Legal n v i) (k : Legal n u j)
    (he : key n v i = key n u j) : v=u ∧ i=j := by
  rcases lt_trichotomy v u with hl|rfl|hl
  · exact ((key_step hl h.level).ne he).elim
  · exact ⟨rfl,Nat.add_left_cancel he⟩
  · exact ((key_step hl k.level).ne he.symm).elim

theorem Legal.prev (h : Legal n v (i+1)) : Legal n v i := ⟨h.1,(Nat.le_succ _).trans h.2⟩
theorem Legal.down (h : Legal n v (i+1)) : Legal n (lower v i) (BSV2.Bundle.down v i) := by
  obtain ⟨h₁,h₂⟩ := lower_bound h.pos h.2
  exact ⟨mem_initial.mpr ⟨h₁,h₂.le.trans (mem_initial.mp h.1).2⟩,down_le h.pos h.2⟩

def regs (s : Mem) (n d a f : ℕ) :=
  frame s [n.sqrt,d,n,a,f,step n,bits n,BSV2.Bundle.slots n,BSV2.Bundle.limit n]

structure Space (n b d a f B : ℕ) : Prop where
  large : Large n b
  word : (n+2)^6 ≤ B
  factors : d+Factors.span n ≤ a
  area : a+capacity n ≤ B
  input : f ≤ B

theorem Space.walk (h : Space n b d a f B) (s : Mem) : Walk (regs s n d a f) n d a B :=
  ⟨rfl,rfl,rfl,h.factors,(Nat.le_add_right ..).trans h.area⟩

theorem Space.low (h : Space n b d a f B) : n+2 ≤ B :=
  (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h.word

theorem Space.params (h : Space n b d a f B) :
    BSV2.Bundle.limit n ≤ n ∧ step n ≤ n ∧ BSV2.Bundle.slots n ≤ n ∧ bits n ≤ n ∧ 1 < base n := by
  have ht := h.large.table_size.trans (Nat.sqrt_le_self _)
  have hb := h.large.base_le.trans ht
  have hs := h.large.slots_le.trans ((height_le (Nat.sqrt_pos.mp h.large.sqrt_pos)).trans
    (Nat.sqrt_le_self n))
  have hm := h.large.step_le.trans hs
  have he : bits n < base n := Nat.lt_two_pow_self
  have hk := safe_room n
  have hh : 0 < safe n := by unfold safe; positivity
  omega

theorem Space.multiply (h : Space n b d a f B) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    x*y ≤ B :=
  (Nat.mul_le_mul (hx.trans (by omega : n ≤ n+1)) (hy.trans (by omega : n ≤ n+1))).trans
    ((Nat.le_add_left _ a).trans h.area)

theorem book_row (h : Factors.Book m d v v) (hv : 0<v) (hi : i ≤ degree v) :
    Factors.Row m d i (part v i) (tau (part v i)) (prime v i) (exponent v i) := by
  cases i with
  | zero =>
    rw [part_zero,Boundary.tau_one,exponent,prime_zero,Nat.factorization_zero_right]
    exact h.first
  | succ i =>
    have hp := (prime_next hi).1
    have hq := h.item _ hp (Nat.le_of_dvd hv (Nat.mem_primeFactors.mp hp).2.1)
    rw [rank_prime hi] at hq
    exact hq

end BSV2.RAM.Prefix
