import BSV2.Base
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The input consists of two prefix tables. Only quotient entries are read. -/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {n x y t q : ℕ}

def pref (f : ℕ → R) (q : ℕ) := ∑ i ∈ initial q, f i

def readAt (F : ℕ → R) (q : ℕ) := if q = 0 then 0 else F q

def mass (n : ℕ) (F : ℕ → R) (x : ℕ) := F x - readAt F (previous n x)

/-- Equality of the **provided entries**, without requiring equality on unqueried indices. -/
def OnTable (n : ℕ) (F F' : ℕ → R) : Prop := ∀ x ∈ quotients n, F x = F' x

theorem mass_congr {F F' : ℕ → R} (h : OnTable n F F') (hx : x ∈ quotients n) :
    mass n F x = mass n F' x := by
  unfold mass readAt
  rw [h x hx]
  rcases previous_mem hx with hp|hp
  · simp [hp]
  · rw [h _ hp]

theorem initial_subset {a b : ℕ} (h : a ≤ b) : initial a ⊆ initial b :=
  fun _ hi => mem_initial.mpr ⟨(mem_initial.mp hi).1, (mem_initial.mp hi).2.trans h⟩

theorem pref_ite (h : q ≤ n) (f : ℕ → R) :
    pref f q = ∑ i ∈ initial n, if i ≤ q then f i else 0 := by
  rw [← sum_filter]
  have hs : (initial n).filter (· ≤ q) = initial q := by
    ext i
    simp only [mem_filter, mem_initial]
    omega
  rw [hs]
  rfl

@[simp] theorem pref_zero (f : ℕ → R) : pref f 0 = 0 := by simp [pref, initial]

@[simp] theorem read_pref (f : ℕ → R) (q : ℕ) : readAt (pref f) q = pref f q := by
  unfold readAt
  split
  · subst q; exact (pref_zero f).symm
  · rfl

theorem mass_eq_block (f : ℕ → R) (hx : x ∈ quotients n) :
    mass n (pref f) x = ∑ i ∈ initial n with endpoint n i = x, f i := by
  have hn := (mem_initial.mp (quotient_initial hx)).2
  have hp := previous_lt hx
  unfold mass
  rw [read_pref, pref_ite hn, pref_ite (hp.le.trans hn), ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i hi
  simp only [block_iff hi hx]
  split_ifs <;> first | omega | simp_all only [sub_self, sub_zero]

/-- Summation in the quotient representation with an arbitrary blockwise weight. -/
theorem mass_pair (f a : ℕ → R) (n : ℕ) :
    ∑ x ∈ quotients n, mass n (pref f) x * a x =
      ∑ i ∈ initial n, f i * a (endpoint n i) := by
  have h : ∀ i ∈ initial n, endpoint n i ∈ quotients n := fun _ hi => endpoint_mem hi
  rw [← sum_fiberwise_of_maps_to h (fun i => f i * a (endpoint n i))]
  apply sum_congr rfl
  intro x hx
  rw [mass_eq_block f hx, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem mass_total (f : ℕ → R) (hq : q ∈ quotients n) :
    ∑ x ∈ quotients n, (if x ≤ q then mass n (pref f) x else 0) = pref f q := by
  have h := mass_pair f (fun x => if x ≤ q then (1 : R) else 0) n
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, pref_ite (mem_initial.mp (quotient_initial hq)).2]
  apply sum_congr rfl
  intro i hi
  simp only [endpoint_le hi hq]

/-- The answer at a **quotient** q in the problem statement. -/
def goal (f g : ℕ → R) (q : ℕ) :=
  ∑ i ∈ initial q, ∑ j ∈ initial q, if i*j ≤ q then f i*g j else 0

/-- Symmetric trilinear tensor contracted against the first two legs. -/
def tensor (n : ℕ) (f g : ℕ → R) (t : ℕ) :=
  ∑ x ∈ quotients n, ∑ y ∈ quotients n, if x*y*t ≤ n then f x*g y else 0

theorem tensor_comm (n t : ℕ) (f g : ℕ → R) : tensor n f g t = tensor n g f t := by
  unfold tensor
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [Nat.mul_comm x y, mul_comm (f x)]

theorem expand_goal (f g : ℕ → R) (h : q ≤ n) :
    goal f g q = ∑ i ∈ initial n, ∑ j ∈ initial n, if i*j ≤ q then f i*g j else 0 := by
  unfold goal
  refine sum_subset_zero_on_sdiff (initial_subset h) ?_ ?_
  · intro i hi
    obtain ⟨hi1,hi2⟩ := mem_sdiff.mp hi
    have hq : q < i := lt_of_not_ge (fun he => hi2 (mem_initial.mpr
      ⟨(mem_initial.mp hi1).1, he⟩))
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (not_le.mpr (hq.trans_le (Nat.le_mul_of_pos_right i (mem_initial.mp hj).1)))
  · intro i hi
    apply sum_subset (initial_subset h)
    intro j hj he
    apply ite_eq_right
    intro hj'
    exact he (mem_initial.mpr ⟨(mem_initial.mp hj).1,
      (Nat.le_mul_of_pos_left j (mem_initial.mp hi).1).trans hj'⟩)

theorem pair_expanded (f a : ℕ → R) (ht : t ∈ quotients n) :
    tensor n (mass n (pref f)) a t =
      ∑ i ∈ initial n, ∑ y ∈ quotients n, if i*y*t ≤ n then f i*a y else 0 := by
  let b (x : ℕ) := ∑ y ∈ quotients n, if x*y*t ≤ n then a y else 0
  have h := mass_pair f b n
  simp only [b, mul_sum, mul_ite, mul_zero] at h
  unfold tensor
  rw [h]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro y hy
  simp only [Nat.mul_assoc, endpoint_cut hi (Nat.mul_pos (quotient_pos hy) (quotient_pos ht))]

/-- Lemma 2.1 with the actual two prefix inputs. -/
theorem mass_reduction (f g : ℕ → R) (ht : t ∈ quotients n) :
    tensor n (mass n (pref f)) (mass n (pref g)) t = goal f g (n/t) := by
  rw [pair_expanded f _ ht, expand_goal f g (Nat.div_le_self n t)]
  apply sum_congr rfl
  intro i hi
  have h := mass_pair g (fun y => if y*i*t ≤ n then f i else 0) n
  simp only [mul_ite, mul_zero] at h
  calc
    _ = ∑ y ∈ quotients n, if y*i*t ≤ n then mass n (pref g) y * f i else 0 := by
      apply sum_congr rfl
      intro y _
      rw [Nat.mul_comm y i, mul_comm (f i)]
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro j hj
      simp only [Nat.mul_comm i j, Nat.le_div_iff_mul_le (quotient_pos ht), Nat.mul_assoc,
        endpoint_cut hj (Nat.mul_pos (mem_initial.mp hi).1 (quotient_pos ht)), mul_comm (f i)]

theorem tensor_congr {f g f' g' : ℕ → R} (hf : OnTable n f f') (hg : OnTable n g g') :
    tensor n f g t = tensor n f' g' t := by
  unfold tensor
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [hf _ hx, hg _ hy]

/-- Arbitrary values off the two tables may be discarded even for composite moduli. -/
theorem quotient_answer {f g F G : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (hq : q ∈ quotients n) :
    tensor n (mass n F) (mass n G) (n/q) = goal f g q := by
  have a : OnTable n (mass n F) (mass n (pref f)) := fun _ hx => mass_congr hf hx
  have b : OnTable n (mass n G) (mass n (pref g)) := fun _ hx => mass_congr hg hx
  rw [tensor_congr a b, mass_reduction f g (dual_closed hq), dual_involutive hq]

end BSV2

