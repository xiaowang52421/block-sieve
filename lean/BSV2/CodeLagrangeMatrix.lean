import BSV2.CodeLagrangeValues

/-! Identify the generated coefficients with the exact matrix used by the recovery theorem. -/
namespace BSV2.Coding.Lagrange
open Polynomial Finset Matrix
noncomputable section
variable {A : Type} [CommRing A] {k t : ℕ} {z : Fin k → A} {i j : Fin k}

def columns (z : Fin k → A) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun j i => (col z i k).coeff j.val

theorem eval_entry (z : Fin k → A) (j i : Fin k) :
    (vandermonde z * columns z) j i = (col z i k).eval (z j) := by
  rw [Matrix.mul_apply,eval_eq_sum_range' (small z i),← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  rw [vandermonde_apply,mul_comm]
  rfl

theorem inverse (hz : Separated z) : (vandermonde z)⁻¹=columns z := by
  apply Matrix.inv_eq_right_inv
  ext j i
  rw [eval_entry,Matrix.one_apply]
  by_cases h : j=i
  · rw [ite_eq_left h,h,diagonal hz _ le_rfl]
  rw [ite_eq_right h,off h j.isLt le_rfl]

theorem entry (hz : Separated z) (j i : Fin k) :
    (vandermonde z)⁻¹ j i = (col z i k).coeff j.val := by
  rw [inverse hz]
  rfl

theorem shift_coeff (f : A[X]) (t : ℕ) :
    (X*f).coeff t = if t=0 then 0 else f.coeff (t-1) := by
  cases t with
  | zero => simp
  | succ t => simp [coeff_X_mul]

theorem extend_coeff (x y : A) (f : A[X]) (t : ℕ) :
    (extend x y f).coeff t = Ring.inverse (x-y) * ((X*f).coeff t - y*f.coeff t) := by
  rw [extend,coeff_C_mul,sub_mul,coeff_sub,coeff_C_mul]

end

end BSV2.Coding.Lagrange
