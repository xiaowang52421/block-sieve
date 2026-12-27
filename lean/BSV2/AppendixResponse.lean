import BSV2.AppendixLift

/-!
Syndrome recovery. The response is an explicit linear matrix on s symbols
per frequency. Only the k nonzero discrepancies enter the k by k inverse.
The same formulas apply to k = 0.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {E J I : Type} [CommRing E] {k s : ℕ}

def select [DecidableEq J] (c : I → J) : Matrix I J E :=
  Matrix.of fun i j => if c i = j then 1 else 0

def parity (z : J → E) (s : ℕ) : Matrix (Fin s) J E :=
  Matrix.of fun n j => z j ^ n.val

theorem select_mulVec [Fintype J] [DecidableEq J] (c : I → J) (x : J → E) (i : I) :
    (select c).mulVec x i = x (c i) := by
  simp only [select,Matrix.mulVec,dotProduct,of_apply,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq]

theorem select_scatter [Fintype I] [DecidableEq J] {c : I → J}
    (hc : Function.Injective c) (x : J → E) (hx : ∀ j, j ∉ Set.range c → x j = 0) :
    (select c).transpose.mulVec (x ∘ c) = x := by
  funext j
  simp only [Matrix.mulVec,dotProduct,transpose_apply,select,of_apply,ite_mul,one_mul,zero_mul,
    Function.comp_apply]
  by_cases hj : j ∈ Set.range c
  · obtain ⟨i,rfl⟩ := hj
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact ite_eq_left rfl
    · exact fun t _ ht => ite_eq_right (fun he => ht (hc he))
  · rw [hx j hj]
    exact sum_eq_zero fun i _ => ite_eq_right (fun hi => hj ⟨i,hi⟩)

theorem parity_block [Fintype J] [DecidableEq J] (z : J → E) (c : Fin k → J) (hk : k ≤ s) :
    select (Fin.castLE hk) * parity z s * (select c).transpose =
      (vandermonde (z ∘ c)).transpose := by
  ext i j
  rw [Matrix.mul_apply,transpose_apply,vandermonde_apply]
  simp only [transpose_apply,select,of_apply,mul_ite,mul_one,mul_zero]
  rw [Fintype.sum_ite_eq,Matrix.mul_apply]
  simp only [of_apply,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq]
  rfl

def responseSpec [Fintype J] (z : J → E) (v : J → E) (a : E)
    (R : Matrix (Fin s) (Fin s) E) :=
  ∀ x : J → E, ∀ j, v j ≠ a →
    (parity z s).transpose.mulVec
      (R.mulVec ((parity z s).mulVec (fun i => (v i-a)*x i))) j = x j

variable [Fintype J] [DecidableEq J]

theorem block_readout (z : J → E) (c : Fin k → J) (hk : k ≤ s)
    (x : Fin k → E) (i : Fin k) :
    (parity z s).transpose.mulVec ((select (Fin.castLE hk)).transpose.mulVec x) (c i) =
      (vandermonde (z ∘ c)).mulVec x i := by
  rw [← select_mulVec c ((parity z s).transpose.mulVec
      ((select (Fin.castLE hk)).transpose.mulVec x)) i,mulVec_mulVec,mulVec_mulVec]
  have h := congrArg Matrix.transpose (parity_block z c hk)
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,← Matrix.mul_assoc] at h
  rw [h]

theorem block_syndrome (z : J → E) {c : Fin k → J} (hc : Function.Injective c) (hk : k ≤ s)
    (x : J → E) (hx : ∀ j, j ∉ Set.range c → x j = 0) :
    (select (Fin.castLE hk)).mulVec ((parity z s).mulVec x) =
      (vandermonde (z ∘ c)).transpose.mulVec (x ∘ c) := by
  rw [← parity_block z c hk,← mulVec_mulVec,select_scatter hc x hx,← mulVec_mulVec]

noncomputable def response (z v : J → E) (a : E) (c : Fin k → J) (hk : k ≤ s) :=
  let P : Matrix (Fin k) (Fin s) E := select (Fin.castLE hk)
  let V := vandermonde (z ∘ c)
  let D := diagonal fun i => Ring.inverse (v (c i)-a)
  P.transpose * (V⁻¹ * (D * (V.transpose⁻¹ * P)))

theorem response_ok {z : J → E} (hz : Separated z)
    (v : J → E) (a : E) {c : Fin k → J} (hc : Function.Injective c)
    (hs : ∀ j, j ∈ Set.range c ↔ v j ≠ a) (hk : k ≤ s)
    (hu : ∀ j, v j ≠ a → IsUnit (v j-a)) :
    responseSpec z v a (response z v a c hk) := by
  intro x j hj
  obtain ⟨i,rfl⟩ := (hs j).mpr hj
  let V := vandermonde (z ∘ c)
  have hdet : IsUnit V.det := Coding.separated_det
    (show Coding.Separated (z ∘ c) from fun t u h => hz _ _ (fun he => h (hc he)))
  have hdet' : IsUnit V.transpose.det := by rw [det_transpose]; exact hdet
  let err := fun j => (v j-a)*x j
  have he : ∀ j, j ∉ Set.range c → err j = 0 := by
    intro j hn
    have h : v j = a := not_ne_iff.mp (mt (hs j).mpr hn)
    simp [err,h]
  unfold response
  dsimp only
  rw [← mulVec_mulVec,block_readout,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      block_syndrome z hc hk err he,mulVec_mulVec _ (V.transpose)⁻¹ V.transpose]
  rw [nonsing_inv_mul _ hdet',one_mulVec,mulVec_mulVec,mul_nonsing_inv _ hdet,one_mulVec,
      mulVec_diagonal,Function.comp_apply]
  unfold err
  rw [← mul_assoc,Ring.inverse_mul_cancel _ (hu _ hj),one_mul]

end BSV2.Appendix
