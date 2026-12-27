import BSV2.Center

/-! Short products: pad by zero, split by residue, pair against the complementary divisor. -/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {n S t u v m : ℕ}

def masked (m : ℕ) (A : ℕ → ℕ) (f : ℕ → R) (a x : ℕ) : R :=
  if x ≤ m ∧ A x % 64 = a then f x else 0

theorem masked_mul (f g : ℕ → R) (A : ℕ → ℕ) (m a b : ℕ) (hu : 0 < u) :
    dirMul (masked m A f a) (masked m A g b) u =
    ∑ x ∈ initial m, ∑ y ∈ initial m, if x*y=u then
      (if A x%64 = a then f x else 0) * (if A y%64 = b then g y else 0) else 0 := by
  have he : u ∈ initial (m+u) := mem_initial.mpr ⟨hu, by omega⟩
  rw [diag_ite _ _ he]
  symm
  have hs := initial_subset (Nat.le_add_right m u)
  refine sum_subset_zero_on_sdiff hs ?_ ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    have h : ¬ x ≤ m := fun hl => h2 (mem_initial.mpr ⟨(mem_initial.mp h1).1, hl⟩)
    simp [masked,h]
  · intro x hx
    refine sum_subset_zero_on_sdiff hs ?_ ?_
    · intro y hy
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
      have h : ¬ y ≤ m := fun hl => h2 (mem_initial.mpr ⟨(mem_initial.mp h1).1, hl⟩)
      simp [masked,h]
    · intro y hy
      simp [masked, (mem_initial.mp hx).2,(mem_initial.mp hy).2]

def classWeight (L : Labels n S) (t a b : ℕ) : R :=
  if residue a b (L.C t % 64) (cutoff n S % 64) then 1 else 0

def classProduct (L : Labels n S) (f g : ℕ → R) (u t : ℕ) :=
  ∑ a ∈ range 64, ∑ b ∈ range 64, classWeight L t a b *
    dirMul (masked n.sqrt L.A f a) (masked n.sqrt L.A g b) u

theorem classProduct_eq (L : Labels n S) (f g : ℕ → R) (hu : 0 < u) :
    classProduct L f g u t =
      ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt,
        if x*y = u ∧ useTag L x y t then f x * g y else 0 := by
  unfold classProduct
  simp only [masked_mul _ _ _ _ _ _ hu, mul_sum]
  have interchange {A B X Y : Finset ℕ} (w : ℕ → ℕ → ℕ → ℕ → R) :
      (∑ a ∈ A, ∑ b ∈ B, ∑ x ∈ X, ∑ y ∈ Y, w a b x y) =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ a ∈ A, ∑ b ∈ B, w a b x y := by
    calc
      _ = ∑ a ∈ A, ∑ x ∈ X, ∑ y ∈ Y, ∑ b ∈ B, w a b x y := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
  rw [interchange]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  by_cases h : x*y = u
  · have hx' : L.A x % 64 ∈ range 64 := mem_range.mpr (Nat.mod_lt _ (by decide))
    have hy' : L.A y % 64 ∈ range 64 := mem_range.mpr (Nat.mod_lt _ (by decide))
    rw [sum_eq_single_of_mem _ hx']
    · rw [sum_eq_single_of_mem _ hy']
      · simp only [classWeight, useTag, h, true_and, ite_true, ite_mul, one_mul, zero_mul]
      · intro b _ hb
        simp [Ne.symm hb]
    · intro a _ ha
      simp [Ne.symm ha]
  · simp [h]

theorem dual_divisor {v u : ℕ} (hu : u ∈ v.divisors) : v/u ∈ v.divisors := by
  have hd := Nat.mem_divisors.mp hu
  exact Nat.mem_divisors.mpr ⟨⟨u,(Nat.div_mul_cancel hd.1).symm⟩,hd.2⟩

theorem divisor_dual {v u : ℕ} (hu : u ∈ v.divisors) : v/(v/u) = u := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (dual_divisor hu))
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (dual_divisor hu)).1,
    Nat.div_mul_cancel (Nat.mem_divisors.mp hu).1]

theorem sum_complement (K : ℕ → R) (t v : ℕ) :
    (∑ u ∈ v.divisors, if v/u = t then K u else 0) =
    if t ∈ v.divisors then K (v/t) else 0 := by
  calc
    _ = ∑ u ∈ v.divisors, if u = t then K (v/u) else 0 := by
      refine sum_bij' (fun u _ => v/u) (fun u _ => v/u)
        (fun _ h => dual_divisor h) (fun _ h => dual_divisor h)
        (fun _ h => divisor_dual h) (fun _ h => divisor_dual h) ?_
      intro u hu
      rw [divisor_dual hu]
    _ = _ := sum_ite_eq' _ _ (fun i => K (v/i))

def repairedSite (L : Labels n S) (f g : ℕ → R) (t v : ℕ) :=
  ∑ u ∈ v.divisors, if v/u = t then classProduct L f g u t else 0

theorem repairedSite_eq (L : Labels n S) (f g : ℕ → R) (ht : 0 < t) (hv : 0 < v) :
    repairedSite L f g t v = fixAt L f g t v := by
  unfold repairedSite fixAt
  rw [sum_complement (fun u => classProduct L f g u t)]
  by_cases h : t ∈ v.divisors
  · rw [ite_eq_left h, classProduct_eq _ _ _ (Nat.pos_of_mem_divisors (dual_divisor h))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have he : x*y*t = v ↔ x*y = v/t := by
      have hh := Nat.div_mul_cancel (Nat.mem_divisors.mp h).1
      exact ⟨fun hx => Nat.eq_of_mul_eq_mul_right ht (hx.trans hh.symm),
        fun hx => by rw [hx,hh]⟩
    simp only [he]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right fun hx => ?_
    exact h (Nat.mem_divisors.mpr ⟨⟨x*y, (Nat.mul_comm _ _).trans hx.1 |>.symm⟩,hv.ne'⟩)

def shortRepairs (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  ∑ v ∈ window n S, repairedSite L f g t v

theorem shortRepairs_eq (L : Labels n S) (f g : ℕ → R) (ht : 0 < t) :
    shortRepairs L f g t = fixAll L f g t :=
  sum_congr rfl fun _ hv => repairedSite_eq _ _ _ ht (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1)

end BSV2

