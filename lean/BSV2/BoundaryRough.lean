import BSV2.BoundaryFactors

/-!
Duplicate-free rough-divisor counting. We use the dyadic scale Z = 2^u.
The set below includes every possible crossing suffix at this scale. Its
harmonic sum is bounded using the injection (a,c) -> a*c with 1 ≤ a ≤ Z.
-/

namespace BSV2.Boundary

open Finset

variable {n m W H ell u t v c p : ℕ}

def rough (m u t : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun c =>
    m < c * (2^u)^t ∧ ∀ a ∈ Icc 1 (2^u), a.Coprime c

theorem mem_rough : c ∈ rough m u t ↔
    (1 ≤ c ∧ c ≤ m) ∧ m < c * (2^u)^t ∧ ∀ a ∈ Icc 1 (2^u), a.Coprime c := by
  simp only [rough, mem_filter, mem_Icc]

theorem rough_inj (m u t : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) ↑(Icc 1 (2^u) ×ˢ rough m u t) := by
  rintro ⟨a,c⟩ hx ⟨b,d⟩ hy h
  obtain ⟨ha,hc⟩ := mem_product.mp hx
  obtain ⟨hb,hd⟩ := mem_product.mp hy
  obtain ⟨hal,hau⟩ := mem_Icc.mp ha
  obtain ⟨hbl,hbu⟩ := mem_Icc.mp hb
  have he := BlockSieve.DivisorCounts.rough_injective (2^u) a b c d hal hbl hau hbu
    (fun p hp hz => (mem_rough.mp hc).2.2 p (mem_Icc.mpr ⟨hp,hz⟩))
    (fun p hp hz => (mem_rough.mp hd).2.2 p (mem_Icc.mpr ⟨hp,hz⟩)) h
  exact Prod.ext he.1 he.2

theorem rough_image_subset (m u t : ℕ) :
    let a := m / (2^u)^t + 1
    ((Icc 1 (2^u) ×ˢ rough m u t).image (fun x => x.1*x.2)) ⊆
      Ico a (a * 2^(u*(t+1))) := by
  intro a
  have hz : 0 < (2^u)^t := by positivity
  have hmax : m < a * (2^u)^t :=
    (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)
  intro z hzmem
  obtain ⟨⟨d,c⟩,hmem,rfl⟩ := mem_image.mp hzmem
  obtain ⟨hd,hc⟩ := mem_product.mp hmem
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  obtain ⟨⟨_,hcm⟩,hcl,_⟩ := mem_rough.mp hc
  have hac : a ≤ c := (Nat.div_lt_iff_lt_mul hz).mpr hcl
  refine mem_Ico.mpr ⟨hac.trans (Nat.le_mul_of_pos_left c hd1), ?_⟩
  change d*c < a*2^(u*(t+1))
  calc
    _ ≤ 2^u*m := Nat.mul_le_mul hd2 hcm
    _ < 2^u * (a*(2^u)^t) := Nat.mul_lt_mul_of_pos_left hmax (by positivity)
    _ = _ := by rw [pow_mul, pow_succ]; ac_rfl

theorem rough_harmonic (m t : ℕ) (hu : 0 < u) :
    (∑ c ∈ rough m u t, 1 / (c:ℝ)) ≤ 2*((t:ℝ)+1) := by
  let head := m / (2^u)^t + 1
  let mul : ℕ × ℕ → ℕ := fun x => x.1*x.2
  let im := (Icc 1 (2^u) ×ˢ rough m u t).image mul
  have heq : harmonic (2^u) * (∑ c ∈ rough m u t, 1 / (c:ℝ)) =
      ∑ d ∈ im, 1/(d:ℝ) := by
    unfold harmonic im
    rw [sum_mul_sum, sum_image (rough_inj m u t), sum_product]
    refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
    simp [mul_comm]
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ)/2 by positivity)
  calc
    _ ≤ harmonic (2^u) * (∑ c ∈ rough m u t, 1 / (c:ℝ)) := by
      exact mul_le_mul_of_nonneg_right (harmonic_dyadic_lower u) (sum_nonneg fun _ _ => by positivity)
    _ = _ := heq
    _ ≤ ∑ d ∈ Ico head (head*2^(u*(t+1))), 1/(d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (rough_image_subset m u t) (by intros; positivity)
    _ ≤ ((u*(t+1):ℕ):ℝ) :=
      (scaled_harmonic (a:=head) (Nat.succ_pos _) (u*(t+1))).2
    _ = _ := by push_cast; ring

def candidateTails (m u t v : ℕ) : Finset ℕ :=
  (rough m u t).filter (· ∣ v)

theorem rough_count_identity (n m W u t : ℕ) :
    (∑ v ∈ V n m W, (candidateTails m u t v).card) =
      ∑ c ∈ rough m u t, counts n m W c := by
  simp only [candidateTails,counts,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

theorem rough_count_le (n t : ℕ) (hu : 0 < u) (hw : m ≤ W) :
    (∑ v ∈ V n m W, (candidateTails m u t v).card) ≤ 6 * W * (t+1) := by
  rw [rough_count_identity]
  have hreal : (∑ c ∈ rough m u t, (counts n m W c:ℝ)) ≤
      6 * (W:ℝ) * (t+1) := by
    calc
      _ ≤ ∑ c ∈ rough m u t, 3*(W:ℝ)*(1/(c:ℝ)) := by
        refine sum_le_sum fun c hc => ?_
        have h := (mem_rough.mp hc).1
        rw [mul_one_div]
        exact counts_cast_le n hw h.1 h.2
      _ ≤ _ := by
        rw [← mul_sum]
        have h := mul_le_mul_of_nonneg_left (rough_harmonic m t hu)
          (show 0 ≤ 3*(W:ℝ) by positivity)
        linarith only [h]
  exact_mod_cast hreal

/-- Aggregating all dyadic scales without introducing a logarithm of m. -/
def roughMass (m ell v : ℕ) : ℕ :=
  ∑ j ∈ range ell, (candidateTails m (2^j) (8192*ell^2) v).card

theorem roughMass_sum_le (n : ℕ) (hw : m ≤ W) (hp : 1 ≤ ell) :
    (∑ v ∈ V n m W, roughMass m ell v) ≤ 49158 * W * ell^3 := by
  unfold roughMass
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range ell, 6*W*(8192*ell^2+1) :=
      sum_le_sum fun j _ => rough_count_le n _ (show 0 < 2^j by positivity) hw
    _ = ell * (6*W*(8192*ell^2+1)) := by simp
    _ ≤ ell * (6*W*(8193*ell^2)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      have h : 1 ≤ ell^2 := one_le_pow₀ hp
      omega
    _ = _ := by ring

end BSV2.Boundary
