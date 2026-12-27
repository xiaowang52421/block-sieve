import BSV2.SparseCountNode

/-!
Dense interpolation is used only on the assigned rows. The list of chosen
points is the actual first-hit list. This budget includes the scan of s
point positions, a cubic loop, and quadratic evaluation of the resulting
matrix at each base coordinate.
-/
namespace BSV2.SparseCount
open Finset
variable {G H ell s k b i : ℕ} {I : Fin G → Type}

/-- The innermost k-loop is elimination. Three further visits per entry
cover coefficient setup, the stored inverse, and a matrix-vector pass. -/
def interpolationLoops (s k : ℕ) :=
  s + ∑ _a ∈ range k, (1 + ∑ _b ∈ range k, (3 + ∑ _c ∈ range k, 1))

theorem interpolationLoops_eq (s k : ℕ) :
    interpolationLoops s k = s + k*(1+k*(3+k)) := by
  simp [interpolationLoops,smul_eq_mul]

theorem interpolationLoops_le (hH : 1 ≤ H) (hs : s ≤ 2*H) (hk : k ≤ s) :
    interpolationLoops s k ≤ 24*H^3 := by
  have hk' := hk.trans hs
  have h2 : H ≤ H^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hH
  have h3 : H^2 ≤ H^3 := Nat.pow_le_pow_right hH (by decide)
  rw [interpolationLoops_eq]
  calc
    _ ≤ 2*H + (2*H)*(1+(2*H)*(3+2*H)) := by gcongr
    _ = 4*H + 12*H^2 + 8*H^3 := by ring
    _ ≤ _ := by omega

theorem rare_row_arithmetic {a N t : ℕ} (hk : 1 ≤ k) (hH : 1 ≤ H)
    (ht : 3 ≤ t) (hrows : a*k*H^t ≤ s*N) :
    a*H^3 ≤ s*N := by
  have h3 : H^3 ≤ H^t := Nat.pow_le_pow_right hH ht
  have ha : a ≤ a*k := Nat.le_mul_of_pos_right _ hk
  exact (Nat.mul_le_mul ha h3).trans hrows

variable [∀ i, Fintype (I i)]

def recoverWork (w : ∀ i, I i → ℤ) (ell b i e q : ℕ) :=
  ∑ x ∈ assigned w ell b i, ell^q*e*
    interpolationLoops (G/2^i) (firstHits w ell (2^i) (need ell b (2^i)) x).length

theorem recoverWork_eq (w : ∀ i, I i → ℤ) (ell b e q : ℕ) (hi : 1 ≤ i) :
    recoverWork w ell b i e q = (assigned w ell b i).card * (ell^q*e*
      interpolationLoops (G/2^i) (need ell b (2^i))) := by
  refine sum_const_nat fun x hx => ?_
  rw [(assigned_hits w hi hx).1]

theorem recoverWork_le (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : 1 ≤ H)
    (hh : H ≤ 2^ell) (hG : G ≤ 2*H) (hi : i ∈ validScales G ell b)
    (e q : ℕ) :
    recoverWork w ell b i e q ≤
      24 * ell^q * e * Fintype.card (Address I) * (G/2^i) := by
  obtain ⟨⟨hi',_⟩,hk⟩ := mem_validScales.mp hi
  have hs : G/2^i ≤ 2*H := (Nat.div_le_self ..).trans hG
  have hu := rare_row_arithmetic (need_pos ..) hH (by decide : 3 ≤ 500)
    (assigned_le w hw hh b hi')
  rw [recoverWork_eq _ _ _ _ _ hi']
  calc
    _ ≤ (assigned w ell b i).card * (ell^q*e*(24*H^3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (interpolationLoops_le hH hs hk))
    _ = 24*ell^q*e*((assigned w ell b i).card*H^3) := by ring
    _ ≤ 24*ell^q*e*((G/2^i)*Fintype.card (Address I)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end BSV2.SparseCount
