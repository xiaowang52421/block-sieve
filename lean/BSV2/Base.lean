import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Divisors

/-! Quotient geometry. All interval endpoints and all divisions are natural numbers. -/
namespace BSV2
open Finset

/-- Positive integers at most k. -/
def initial (k : ℕ) := Icc 1 k

@[simp] theorem mem_initial {i k : ℕ} : i ∈ initial k ↔ 0 < i ∧ i ≤ k := by
  simp only [initial, mem_Icc, Nat.succ_le_iff]

@[simp] theorem card_initial (k : ℕ) : (initial k).card = k := by
  simp [initial, Nat.card_Icc]

/-- The set of distinct quotient endpoints. -/
def quotients (n : ℕ) := (initial n).image (fun i => n / i)

def H (n : ℕ) := Nat.log 2 n.sqrt + 1
def ell (n : ℕ) := Nat.clog 2 (H n) + 1
def width (n S : ℕ) := (8*n + S - 1) / S
def window (n S : ℕ) := Ioc (n - width n S) n

variable {n i j x t : ℕ}

theorem dual_mem (hi : i ∈ initial n) : n / i ∈ quotients n :=
  mem_image_of_mem _ hi

theorem quotient_cases (hx : x ∈ quotients n) : ∃ i ∈ initial n, n / i = x :=
  mem_image.mp hx

theorem quotient_initial (hx : x ∈ quotients n) : x ∈ initial n := by
  obtain ⟨i, hi, rfl⟩ := quotient_cases hx
  exact mem_initial.mpr ⟨Nat.div_pos (mem_initial.mp hi).2 (mem_initial.mp hi).1,
    Nat.div_le_self ..⟩

theorem quotient_pos (hx : x ∈ quotients n) : 0 < x :=
  (mem_initial.mp (quotient_initial hx)).1

theorem dual_closed (ht : t ∈ quotients n) : n / t ∈ quotients n :=
  dual_mem (quotient_initial ht)

theorem le_double (hi : i ∈ initial n) : i ≤ n / (n / i) :=
  (Nat.le_div_iff_mul_le (quotient_pos (dual_mem hi))).mpr (Nat.mul_div_le n i)

theorem dual_involutive (ht : t ∈ quotients n) : n / (n / t) = t := by
  refine le_antisymm ?_ (le_double (quotient_initial ht))
  obtain ⟨i, hi, rfl⟩ := quotient_cases ht
  exact Nat.div_le_div_left (le_double hi) (mem_initial.mp hi).1

theorem dual_antitone_iff (hi : i ∈ initial n) (ht : t ∈ quotients n) :
    i ≤ t ↔ n / t ≤ n / i := by
  refine ⟨fun h => Nat.div_le_div_left h (mem_initial.mp hi).1, fun h => ?_⟩
  calc
    i ≤ n / (n / i) := le_double hi
    _ ≤ n / (n / t) := Nat.div_le_div_left h (quotient_pos (dual_closed ht))
    _ = t := dual_involutive ht

/-- The endpoint of the block containing i. -/
def endpoint (n i : ℕ) := n / (n / i)

theorem endpoint_mem (hi : i ∈ initial n) : endpoint n i ∈ quotients n :=
  dual_closed (dual_mem hi)

theorem endpoint_le (hi : i ∈ initial n) (ht : t ∈ quotients n) :
    endpoint n i ≤ t ↔ i ≤ t := by
  rw [dual_antitone_iff (quotient_initial (endpoint_mem hi)) ht, dual_antitone_iff hi ht]
  unfold endpoint
  rw [dual_involutive (dual_mem hi)]

/-- Product cuts are constant on entire quotient blocks, even when the cut is zero. -/
theorem endpoint_cut (hi : i ∈ initial n) (hj : 0 < j) :
    endpoint n i * j ≤ n ↔ i * j ≤ n := by
  rw [← Nat.le_div_iff_mul_le hj, ← Nat.le_div_iff_mul_le hj]
  by_cases h : j ≤ n
  · exact endpoint_le hi (dual_mem (mem_initial.mpr ⟨hj, h⟩))
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h)]
    exact iff_of_false (Nat.not_le.mpr (quotient_pos (endpoint_mem hi)))
      (Nat.not_le.mpr (mem_initial.mp hi).1)

def previous (n x : ℕ) := n / (n / x + 1)

theorem previous_lt (hx : x ∈ quotients n) : previous n x < x := by
  apply Nat.lt_of_not_ge
  intro h
  have h₁ := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp h
  rw [Nat.mul_comm] at h₁
  exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le (quotient_pos hx)).mpr h₁)

theorem previous_mem (_hx : x ∈ quotients n) :
    previous n x = 0 ∨ previous n x ∈ quotients n := by
  by_cases h : n / x + 1 ≤ n
  · exact .inr (dual_mem (mem_initial.mpr ⟨Nat.succ_pos _,h⟩))
  · exact .inl (Nat.div_eq_of_lt (Nat.lt_of_not_ge h))

theorem block_iff (hi : i ∈ initial n) (hx : x ∈ quotients n) :
    endpoint n i = x ↔ previous n x < i ∧ i ≤ x := by
  have he : i ≤ previous n x ↔ n / x < n / i := by
    unfold previous
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (mem_initial.mp hi).1).symm
  rw [← Nat.not_le, he, dual_antitone_iff hi hx]
  constructor
  · intro h
    have h' := congrArg (n / ·) h
    change n / (n / (n / i)) = n / x at h'
    rw [dual_involutive (dual_mem hi)] at h'
    omega
  · rintro ⟨a,b⟩
    unfold endpoint
    rw [show n / i = n / x by omega, dual_involutive hx]

theorem small_mem (hi : i ∈ initial n.sqrt) : i ∈ quotients n := by
  obtain ⟨hip,hle⟩ := mem_initial.mp hi
  have hd : i ≤ n / i := (Nat.le_div_iff_mul_le hip).mpr (Nat.le_sqrt.mp hle)
  have hi' : i ∈ initial n := mem_initial.mpr ⟨hip, le_trans hd (Nat.div_le_self ..)⟩
  have eq : n / (n / i) = i := by
    apply Nat.div_eq_of_lt_le (Nat.mul_div_le ..)
    have hx := Nat.mod_lt n hip
    have hy := Nat.mod_add_div n i
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact eq ▸ dual_closed (dual_mem hi')

theorem large_dual_small (ht : n.sqrt < t) : n/t ≤ n.sqrt := by
  by_contra! h
  have := Nat.mul_le_mul ht h
  exact Nat.not_le.mpr (Nat.lt_succ_sqrt n) (le_trans this (Nat.mul_div_le ..))

theorem quotients_decomposition (n : ℕ) :
    quotients n = initial n.sqrt ∪ (initial n.sqrt).image (fun i => n / i) := by
  ext x
  rw [mem_union, mem_image]
  constructor
  · intro hx
    rcases le_or_gt x n.sqrt with h|h
    · exact .inl (mem_initial.mpr ⟨quotient_pos hx, h⟩)
    · exact .inr ⟨n/x, mem_initial.mpr ⟨quotient_pos (dual_closed hx), large_dual_small h⟩,
        dual_involutive hx⟩
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact small_mem h
    · exact dual_closed (small_mem hi)

theorem quotient_card_le (n : ℕ) : (quotients n).card ≤ 2*n.sqrt := by
  rw [quotients_decomposition]
  refine (card_union_le ..).trans ?_
  have h : ((initial n.sqrt).image (fun i => n / i)).card ≤ (initial n.sqrt).card :=
    card_image_le
  simp only [card_initial] at h ⊢
  omega

theorem quotient_card_ge (n : ℕ) : n.sqrt ≤ (quotients n).card := by
  simpa using card_le_card (show initial n.sqrt ⊆ quotients n from fun _ h => small_mem h)

theorem small_filter (n : ℕ) : (quotients n).filter (· ≤ n.sqrt) = initial n.sqrt := by
  ext x
  rw [mem_filter]
  exact ⟨fun h => mem_initial.mpr ⟨quotient_pos h.1,h.2⟩,
    fun h => ⟨small_mem h, (mem_initial.mp h).2⟩⟩

theorem one_large (hx : n.sqrt < x) (ht : n.sqrt < t) : n < x*t :=
  lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul hx ht)

end BSV2

