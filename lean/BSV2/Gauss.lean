import BSV2.Chirp

/-! The quadratic sum is a unit even in positive characteristic and with zero divisors. -/
namespace BSV2.Phase
open Finset Matrix
variable {E : Type} [CommRing E] {n : ℕ} (F : Phase E n)

def undo (i : ℕ) := (F.chirp i)^(n-1)

theorem chirp_cancel (i : ℕ) : F.chirp i * F.undo i = 1 := by
  rw [undo, ← pow_succ',Nat.sub_add_cancel F.pos, chirp,← pow_mul,Nat.mul_comm,
    pow_mul,F.periodic,one_pow]

theorem chirp_unit (i : ℕ) : IsUnit (F.chirp i) := isUnit_iff_exists_inv.mpr ⟨_,F.chirp_cancel i⟩
theorem undo_unit (i : ℕ) : IsUnit (F.undo i) := (F.chirp_unit i).pow _

def D := diagonal (fun i : Fin n => F.chirp i.val)
def U := diagonal (fun i : Fin n => F.undo i.val)

theorem du : F.D*F.U = 1 := by
  rw [D,U,diagonal_mul_diagonal]
  simp only [F.chirp_cancel,diagonal_one]

theorem quadratic (ho : n%2=1) :
    F.D * (F.backwardMatrix * (F.D * F.forwardMatrix)) * F.D =
      (F.inv * F.gauss) • F.forwardMatrix := by
  ext a k
  rw [D,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.diagonal_mul, backwardMatrix, forwardMatrix,Matrix.of_apply]
  calc
    _ = F.inv * (∑ j : Fin n, F.chirp (j.val+(n-a.val+k.val))) * F.χ a.val k.val := by
      rw [mul_sum,mul_sum,sum_mul,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = F.inv*(F.chirp a.val * F.rev j.val a.val * F.chirp j.val *
            F.χ j.val k.val * F.chirp k.val) := by ac_rfl
        _ = _ := by rw [F.shear_term ho a.isLt];ac_rfl
    _ = _ := by rw [F.translate]

def reciprocalMatrix := F.U * F.backwardMatrix * F.U * F.forwardMatrix * F.U

theorem reciprocal :
    (F.D * (F.backwardMatrix * (F.D * F.forwardMatrix)) * F.D) * F.reciprocalMatrix = 1 := by
  have d (A : Matrix (Fin n) (Fin n) E) : F.D*(F.U*A) = A := by rw [← mul_assoc,F.du,one_mul]
  have f (A : Matrix (Fin n) (Fin n) E) : F.forwardMatrix*(F.backwardMatrix*A) = A := by
    rw [← mul_assoc,F.product_inverse,one_mul]
  have g (A : Matrix (Fin n) (Fin n) E) : F.backwardMatrix*(F.forwardMatrix*A) = A := by
    rw [← mul_assoc,F.inverse_product,one_mul]
  simp only [reciprocalMatrix,mul_assoc,d,f,g,F.du]

/-- An explicit inverse coefficient. Only fixed local matrix arithmetic is needed. -/
def normalize :=
  let i : Fin n := ⟨0,F.pos⟩
  (F.forwardMatrix*F.reciprocalMatrix) i i

theorem normalizes (ho : n%2=1) : (F.inv*F.gauss)*F.normalize = 1 := by
  have h := F.reciprocal
  rw [F.quadratic ho,smul_mul_assoc] at h
  let i : Fin n := ⟨0,F.pos⟩
  have h' := congrArg (fun A : Matrix (Fin n) (Fin n) E => A i i) h
  exact h'.trans (Matrix.one_apply_eq _)

theorem gauss_unit (ho : n%2=1) : IsUnit F.gauss :=
  isUnit_of_mul_isUnit_right (isUnit_iff_exists_inv.mpr ⟨_,F.normalizes ho⟩)

theorem normalizer_unit (ho : n%2=1) : IsUnit F.normalize :=
  isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans (F.normalizes ho)⟩

/-- The middle two factors are inverse operations. Their companion fibre can
therefore be restored without an independent empty register. -/
theorem synthesize (ho : n%2=1) :
    (F.normalize • F.D) * (F.backwardMatrix * (F.D * F.forwardMatrix)) * F.D =
      F.forwardMatrix := by
  rw [smul_mul_assoc,smul_mul_assoc,F.quadratic ho,smul_smul,mul_comm F.normalize,
    F.normalizes ho,one_smul]

end BSV2.Phase

