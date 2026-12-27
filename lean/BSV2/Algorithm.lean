import BSV2.Repair

/-!
Correctness, independent of any cost assumptions. The functions specify the mathematical
contents of each array. Calling them directly as Lean functions can recompute whole arrays.
-/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {n S t q : ℕ}

def direct (n : ℕ) (F G : ℕ → R) (t : ℕ) :=
  ∑ x ∈ quotients n, mass n F x * readAt G (n / (x*t))

theorem read_congr {G G' : ℕ → R} (hg : OnTable n G G') (q : ℕ) :
    readAt G (n/q) = readAt G' (n/q) := by
  by_cases h : n/q = 0
  · simp [readAt, h]
  · have hq : q ∈ initial n := by
      rcases eq_or_ne q 0 with he|he
      · simp [he] at h
      · exact mem_initial.mpr ⟨Nat.pos_of_ne_zero he,
          le_of_not_gt (fun hq => h (Nat.div_eq_of_lt hq))⟩
    simp only [readAt, hg _ (dual_mem hq)]

theorem read_mass (g : ℕ → R) (q : ℕ) :
    readAt (pref g) (n/q) =
      ∑ y ∈ quotients n, if y ≤ n/q then mass n (pref g) y else 0 := by
  by_cases h : n/q = 0
  · rw [h,read_pref,pref_zero]
    exact (sum_eq_zero fun y hy => ite_eq_right (not_le.mpr (quotient_pos hy))).symm
  · have hq : q ∈ initial n := by
      rcases eq_or_ne q 0 with he|he
      · simp [he] at h
      · exact mem_initial.mpr ⟨Nat.pos_of_ne_zero he,
          le_of_not_gt (fun hq => h (Nat.div_eq_of_lt hq))⟩
    rw [read_pref, mass_total g (dual_mem hq)]

theorem direct_eq {f g F G : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (ht : t ∈ quotients n) :
    direct n F G t = tensor n (mass n (pref f)) (mass n (pref g)) t := by
  unfold direct tensor
  apply sum_congr rfl
  intro x hx
  rw [mass_congr hf hx, read_congr hg, read_mass, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_ite, mul_zero,Nat.mul_comm x y,Nat.mul_assoc]
  simp only [Nat.le_div_iff_mul_le (Nat.mul_pos (quotient_pos hx) (quotient_pos ht))]

/-- Reassemble the four mutually disjoint boxes. -/
def join (n : ℕ) (F G main repair : ℕ → R) (t : ℕ) :=
  let f := mass n F
  let g := mass n G
  if t ≤ n.sqrt then
    main t + repair t + pull n.sqrt (tail n F) g t + pull n.sqrt (tail n G) f t
  else pref (dirMul f g) (n/t)

theorem mass_small {F : ℕ → R} {f : ℕ → R} (hf : OnTable n F (pref f)) {i : ℕ}
    (hi : i ∈ initial n.sqrt) :
    mass n F i = mass n (pref f) i :=
  mass_congr hf (small_mem hi)

theorem pull_congr {F G : ℕ → R} {f g : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (ht : 0 < t) :
    pull n.sqrt (tail n F) (mass n G) t =
      pull n.sqrt (tail n (pref f)) (mass n (pref g)) t := by
  unfold pull
  apply sum_congr rfl
  intro y hy
  by_cases h : y*t ≤ n.sqrt
  · have hp := Nat.mul_pos (mem_initial.mp hy).1 ht
    have hq := small_mem (mem_initial.mpr ⟨hp,h⟩)
    have hm : n.sqrt ∈ quotients n := small_mem (mem_initial.mpr ⟨hp.trans_le h,le_rfl⟩)
    unfold tail
    rw [hf _ (dual_closed hq), hf _ hm, mass_small hg hy]
  · simp [h]

theorem core_congr {F G : ℕ → R} {f g : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    core n (mass n F) (mass n G) t = core n (mass n (pref f)) (mass n (pref g)) t := by
  unfold core
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mass_small hf hx, mass_small hg hy]

theorem join_eq {F G main repair : ℕ → R} {f g : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (ht : t ∈ quotients n)
    (h : ∀ i ∈ initial n.sqrt, main i + repair i = core n (mass n F) (mass n G) i) :
    join n F G main repair t = tensor n (mass n (pref f)) (mass n (pref g)) t := by
  unfold join
  dsimp only
  by_cases hsmall : t ≤ n.sqrt
  · have tp := quotient_pos ht
    rw [ite_eq_left hsmall, h _ (mem_initial.mpr ⟨tp,hsmall⟩), core_congr hf hg,
      pull_congr hf hg tp,pull_congr hg hf tp,
      ← wing_eq f _ tp,← wing_eq g _ tp,tensor_split _ _ tp]
  · rw [ite_eq_right hsmall, ← large_t _ _ (not_le.mp hsmall)]
    exact tensor_congr (fun _ hx => mass_congr hf hx) (fun _ hy => mass_congr hg hy)

def usingLabels (L : Labels n S) (F G : ℕ → R) :=
  join n F G (fastMain L (mass n F) (mass n G)) (shortRepairs L (mass n F) (mass n G))

theorem usingLabels_exact {f g F G : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g))
    (L : Labels n S) (hq : q ∈ quotients n) :
    usingLabels L F G (n/q) = goal f g q := by
  unfold usingLabels
  rw [join_eq hf hg (dual_closed hq), mass_reduction _ _ (dual_closed hq), dual_involutive hq]
  intro i hi
  rw [shortRepairs_eq _ _ _ (mem_initial.mp hi).1, core_exact _ _ _ hi]

/-- An executable array specification. A small input is handled by direct quotient evaluation. -/
def answer (n : ℕ) (F G : ℕ → R) (q : ℕ) :=
  if h : 32 ≤ n.sqrt then
    usingLabels (Grid.labels n n.sqrt h le_rfl) F G (n/q)
  else direct n F G (n/q)

theorem answer_exact {f g F G : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (hq : q ∈ quotients n) :
    answer n F G q = goal f g q := by
  unfold answer
  split
  · exact usingLabels_exact hf hg _ hq
  · rw [direct_eq hf hg (dual_closed hq), mass_reduction _ _ (dual_closed hq),
      dual_involutive hq]

/-- All outputs, for arbitrary b (including non-prime b) and arbitrary off-table data. -/
theorem all_quotients_exact (b n : ℕ) (f g F G : ℕ → ZMod b)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (answer n F G) (pref (dirMul f g)) := by
  intro q hq
  rw [answer_exact hf hg hq, pref_dir]

end BSV2

