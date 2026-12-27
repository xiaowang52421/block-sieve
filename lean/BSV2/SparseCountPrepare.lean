import BSV2.SparseCountTransform

/-!
One-time preparation for all scales. We count a complete scan of every
block, extension trials, and the size of a generated copy of every coded
circuit. No factor r appears in this schedule.
-/
namespace BSV2.SparseCount
open Finset Real
variable {G H ell b p e s q i r L beta : ℕ}
  {I : Fin G → Type} {α : ℝ} {F f : ℕ → ℕ → ℕ}

theorem validScales_le (hH : H < 2^ell) (hG : G ≤ 2*H) (beta : ℕ) :
    (validScales G ell beta).card ≤ ell := by
  have hs : validScales G ell beta ⊆ Icc 1 ell := by
    intro i hi
    exact mem_Icc.mpr ⟨(mem_validScales.mp hi).1.1,depth_le hH hG (validScale_length hi)⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs

theorem trial_cap (hp : 2 ≤ p) (hp' : p ≤ H)
    (he : ell ≤ H) (hh : H < 2^ell) (hs : 1 ≤ s) (hs' : s ≤ 2*H) :
    trials p (extDegree p s) ≤ 72*H^7 := by
  have h1 : extDegree p s ≤ 2*H := (extDegree_le hp hh hs').trans (by omega)
  have h2 : p^extDegree p s ≤ 2*H^2 :=
    (extDegree_size hp hs).trans ((Nat.mul_le_mul hp' hs').trans_eq (by ring))
  calc
    _ ≤ _ := trials_le hp _
    _ ≤ (2*H^2)*(2*H)*(2*H^2)*(3*H)^2 := by
      have hl : extDegree p s+1 ≤ 3*H := by omega
      gcongr
    _ = _ := by ring

/-- Per-address work for determining the hits in one partition and
recording phase, complement, and routing data. -/
def routeLoops (G i : ℕ) :=
  G + ∑ _j ∈ range (G/2^i), (2^i + 3)

theorem routeLoops_le (hG : G ≤ 2*H) (i : ℕ) : routeLoops G i ≤ 10*H := by
  have h1 := Nat.div_mul_le_self G (2^i)
  have h2 := Nat.div_le_self G (2^i)
  rw [routeLoops,sum_const,card_range,smul_eq_mul,mul_add]
  omega

theorem common_size (H : ℕ) (he : 1 ≤ e) (L : ℕ) :
    H ≤ localSize H e L ∧ e*H ≤ localSize H e L := by
  have ht : e*H ≤ localSize H e L := by
    rw [mul_comm e,localSize]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨(Nat.le_mul_of_pos_left _ he).trans ht,ht⟩

theorem dense_size (hc : Bounds G H ell e r b p q α F f) (N : ℕ) :
    F N G ≤ 3*ell^q*e*N*H := by
  have h1 : (G:ℝ)+1 ≤ 3*H := by
    exact_mod_cast (by have := hc.axes; have := hc.height; omega : G+1 ≤ 3*H)
  have h2 := (Real.rpow_le_self_of_one_le (by simp : (1:ℝ) ≤ G+1) hc.upper).trans h1
  have ht : (F N G:ℝ) ≤ 3*(ell:ℝ)^q*e*N*H :=
    (hc.dense N G).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  exact_mod_cast ht

variable [∀ i, Fintype (I i)]

theorem group_size (hc : Bounds G H ell e r b p q α F f)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hi : i ∈ validScales G ell beta) :
    group F f w ell beta i e p q ≤ 104*ell^(q+1)*e*Fintype.card (Address I)*H := by
  have h1 : ((G/2^i:ℕ):ℝ)*((2^i:ℕ):ℝ)^α ≤ 2*H := by
    have h2 : (1:ℝ) ≤ ((2^i:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow i 2 (by decide)
    refine (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le h2 hc.upper) (by positivity)).trans ?_
    exact_mod_cast (Nat.div_mul_le_self G (2^i)).trans hc.axes
  have ht : (group F f w ell beta i e p q:ℝ) ≤
      104*(ell:ℝ)^(q+1)*e*Fintype.card (Address I)*H :=
    (group_le hc.dense hc.node hc.nonneg hc.upper w hw hc.height hc.logarithm hc.half hc.axes
      hc.characteristic hi).trans
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
  exact_mod_cast ht

def scaleSetup (F f : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ) (ell beta i e p q : ℕ) :=
  let N := Fintype.card (Address I)
  group F f w ell beta i e p q + N*(routeLoops G i + trials p (extDegree p (G/2^i)))

/-- Trials may be shared across addresses. We charge them even when
repeated independently at each address. -/
theorem scaleSetup_le (hc : Bounds G H ell e r b p q α F f)
    (he : ell ≤ H) (hp : p ≤ H) (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hi : i ∈ validScales G ell beta) (L : ℕ) :
    scaleSetup F f w ell beta i e p q ≤
      186*Fintype.card (Address I)*(localSize H e L)^(q+7) := by
  let N := Fintype.card (Address I)
  let U := localSize H e L
  have hU := common_size H hc.rank L
  have hu : H ≤ U := hU.1
  have hup : 0 < U := hc.height.trans hu
  have h1 : ell^(q+1)*(e*H) ≤ U^(q+7) := by
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (he.trans hu) (q+1)) hU.2).trans
      ((pow_succ U (q+1)).symm.le.trans (Nat.pow_le_pow_right hup (by omega)))
  have hs : G/2^i ≤ 2*H := (Nat.div_le_self ..).trans hc.axes
  have h2 : H^7 ≤ U^(q+7) :=
    (Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hup (by omega))
  have h3 : H ≤ U^(q+7) := hu.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hup (by omega : 1 ≤ q+7))
  have h4 : group F f w ell beta i e p q ≤ 104*N*U^(q+7) := by
    calc
      _ ≤ _ := group_size hc w hw hi
      _ = 104*N*(ell^(q+1)*(e*H)) := by unfold N; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h5 := (routeLoops_le hc.axes i).trans (Nat.mul_le_mul_left _ h3)
  have h6 := (trial_cap hc.characteristic hp he hc.logarithm (validScale_rows hi) hs).trans
    (Nat.mul_le_mul_left _ h2)
  exact (Nat.add_le_add h4 (Nat.mul_le_mul_left N (Nat.add_le_add h5 h6))).trans_eq
    (by unfold N U; ring)

end BSV2.SparseCount
