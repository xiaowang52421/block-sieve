import BSV2.Mass

/-! Exact external regions and the transpose of short Dirichlet multiplication. -/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {n m t q : ℕ}

def dirMul (f g : ℕ → R) (q : ℕ) :=
  ∑ x ∈ q.divisors, f x * g (q/x)

theorem div_in_initial {x : ℕ} (hx : x ∈ q.divisors) (hq : q ≤ m) : x ∈ initial m := by
  obtain ⟨hd, hp⟩ := Nat.mem_divisors.mp hx
  exact mem_initial.mpr ⟨Nat.pos_of_mem_divisors hx, (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hd).trans hq⟩

theorem diag_ite (f g : ℕ → R) (hq : q ∈ initial m) :
    dirMul f g q =
      ∑ x ∈ initial m, ∑ y ∈ initial m, if x*y = q then f x*g y else 0 := by
  obtain ⟨hp,he⟩ := mem_initial.mp hq
  refine sum_subset_zero_on_sdiff (fun _ hx => div_in_initial hx he) ?_ ?_
  · intro x hx
    have hn := (mem_sdiff.mp hx).2
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (fun h => hn (Nat.mem_divisors.mpr ⟨⟨y,h.symm⟩, hp.ne'⟩))
  · intro x hx
    have hx' := Nat.pos_of_mem_divisors hx
    have hd := (Nat.mem_divisors.mp hx).1
    have hb : q / x ∈ initial m :=
      mem_initial.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hx', (Nat.div_le_self ..).trans he⟩
    have eq : ∀ y, x*y = q ↔ y = q/x := by
      intro y
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hx' (h.trans (Nat.mul_div_cancel' hd).symm),
        fun h => h ▸ Nat.mul_div_cancel' hd⟩
    simp only [eq]
    exact (sum_ite_eq_of_mem' _ _ (fun y => f x*g y) hb).symm

theorem dir_pair (m : ℕ) (f g w : ℕ → R) :
    ∑ q ∈ initial m, w q * dirMul f g q =
      ∑ x ∈ initial m, ∑ y ∈ initial m, if x*y ≤ m then w (x*y) * (f x*g y) else 0 := by
  calc
    _ = ∑ q ∈ initial m, ∑ x ∈ initial m, ∑ y ∈ initial m,
        if x*y = q then w q * (f x*g y) else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [diag_ite _ _ hq]
      simp only [mul_sum, mul_ite, mul_zero]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      have hp := Nat.mul_pos (mem_initial.mp hx).1 (mem_initial.mp hy).1
      rw [sum_ite_eq _ _ (fun q => w q * (f x*g y))]
      simp [hp]

theorem pref_dir (q : ℕ) (f g : ℕ → R) : pref (dirMul f g) q = goal f g q := by
  simpa only [one_mul, pref, goal] using dir_pair q f g (fun _ => 1)

/-- Transposing the second argument of Dirichlet multiplication. -/
def pull (m : ℕ) (w f : ℕ → R) (t : ℕ) :=
  ∑ y ∈ initial m, if y*t ≤ m then w (y*t) * f y else 0

theorem pull_spec (m : ℕ) (w f z : ℕ → R) :
    ∑ t ∈ initial m, pull m w f t * z t =
      ∑ q ∈ initial m, w q * dirMul f z q := by
  rw [dir_pair]
  unfold pull
  simp only [sum_mul, ite_mul, zero_mul, mul_assoc]
  rw [sum_comm]

def upper (n : ℕ) := (quotients n).filter (n.sqrt < ·)

theorem mem_upper {x : ℕ} : x ∈ upper n ↔ x ∈ quotients n ∧ n.sqrt < x := mem_filter

theorem split_sum (n : ℕ) (a : ℕ → R) :
    ∑ x ∈ quotients n, a x =
      (∑ x ∈ initial n.sqrt, a x) + ∑ x ∈ upper n, a x := by
  have h := sum_filter_add_sum_filter_not (quotients n) (· ≤ n.sqrt) a
  simp only [small_filter, not_le] at h
  exact h.symm

def tail (n : ℕ) (F : ℕ → R) (q : ℕ) := F (n/q) - F n.sqrt

theorem tail_eq (f : ℕ → R) (hq : q ∈ initial n.sqrt) :
    (∑ x ∈ upper n, if x*q ≤ n then mass n (pref f) x else 0) = tail n (pref f) q := by
  have h1 := (mem_initial.mp hq).1
  have h2 := (mem_initial.mp hq).2
  have hm : n.sqrt ∈ initial n.sqrt := mem_initial.mpr ⟨h1.trans_le h2, le_rfl⟩
  have ht := mass_total f (dual_closed (small_mem hq))
  have hs := mass_total f (small_mem hm)
  rw [split_sum] at ht hs
  have hz : (∑ x ∈ upper n, if x ≤ n.sqrt then mass n (pref f) x else 0) = 0 := by
    exact sum_eq_zero (fun x hx => ite_eq_right (not_le.mpr (mem_upper.mp hx).2))
  rw [hz, add_zero, sum_ite_of_true (fun _ hi => (mem_initial.mp hi).2)] at hs
  have hl : ∀ x ∈ initial n.sqrt, x ≤ n / q := by
    intro x hx
    exact (Nat.le_div_iff_mul_le h1).mpr
      ((Nat.mul_le_mul (mem_initial.mp hx).2 h2).trans (Nat.sqrt_le _))
  rw [sum_ite_of_true hl, hs] at ht
  unfold tail
  rw [← ht, add_sub_cancel_left]
  simp only [Nat.le_div_iff_mul_le h1]

def core (n : ℕ) (f g : ℕ → R) (t : ℕ) :=
  ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt, if x*y*t ≤ n then f x*g y else 0

def wing (n : ℕ) (f g : ℕ → R) (t : ℕ) :=
  ∑ x ∈ upper n, ∑ y ∈ initial n.sqrt, if x*y*t ≤ n then f x*g y else 0

theorem wing_eq (f g : ℕ → R) (ht : 0 < t) :
    wing n (mass n (pref f)) g t = pull n.sqrt (tail n (pref f)) g t := by
  unfold wing pull
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases hy' : y*t ≤ n.sqrt
  · have hq := mem_initial.mpr ⟨Nat.mul_pos (mem_initial.mp hy).1 ht, hy'⟩
    rw [ite_eq_left hy', ← tail_eq f hq, sum_mul]
    simp only [Nat.mul_assoc, ite_mul, zero_mul]
  · rw [ite_eq_right hy']
    apply sum_eq_zero
    intro x hx
    rw [Nat.mul_assoc]
    exact ite_eq_right (not_le.mpr (one_large (mem_upper.mp hx).2 (not_le.mp hy')))

theorem tensor_split (f g : ℕ → R) (ht : 0 < t) :
    tensor n f g t = core n f g t + wing n f g t + wing n g f t := by
  unfold tensor core wing
  rw [split_sum]
  have row (x : ℕ) : (∑ y ∈ quotients n, if x*y*t ≤ n then f x*g y else 0) =
      (∑ y ∈ initial n.sqrt, if x*y*t ≤ n then f x*g y else 0) +
      ∑ y ∈ upper n, if y*x*t ≤ n then g y*f x else 0 := by
    rw [split_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [Nat.mul_comm x y, mul_comm (f x)]
  simp only [row, sum_add_distrib]
  have hz : (∑ x ∈ upper n, ∑ y ∈ upper n, if y*x*t ≤ n then g y*f x else 0) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    exact ite_eq_right (not_le.mpr ((one_large (mem_upper.mp hy).2 (mem_upper.mp hx).2).trans_le
      (Nat.le_mul_of_pos_right _ ht)))
  rw [hz, add_zero, sum_comm (s := initial n.sqrt) (t := upper n)]
  ac_rfl

theorem large_t (f g : ℕ → R) (ht : n.sqrt < t) :
    tensor n f g t = pref (dirMul f g) (n/t) := by
  have ht' : 0 < t := Nat.zero_lt_of_lt ht
  have hq := large_dual_small ht
  rw [pref_dir]
  unfold tensor goal
  simp only [← Nat.le_div_iff_mul_le ht']
  have hi : initial (n/t) ⊆ quotients n := fun _ hx => small_mem (initial_subset hq hx)
  symm
  refine sum_subset_zero_on_sdiff hi ?_ ?_
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    refine sum_eq_zero fun y hy => ite_eq_right fun he => ?_
    exact hb (mem_initial.mpr ⟨quotient_pos ha,
      (Nat.le_mul_of_pos_right _ (quotient_pos hy)).trans he⟩)
  · intro x hx
    refine sum_subset hi fun y hy he => ite_eq_right fun h => ?_
    exact he (mem_initial.mpr ⟨quotient_pos hy,
      (Nat.le_mul_of_pos_left _ (mem_initial.mp hx).1).trans h⟩)

end BSV2

