import BSV2.AppendixProduct

/-! Dense tensor Fourier matrices and their inverses in the axis-call model. -/
namespace BSV2.Appendix
open Matrix Finset
variable {K I J : Type} [CommRing K] {l : ℕ} [NeZero l]

def chars (F : Phase K l) (I : Type) [Fintype I] : Matrix (Vec l I) (Vec l I) K :=
  Matrix.of fun y x => χ F (dot y x)

def dual (F : Phase K l) (I : Type) [Fintype I] : Matrix (Vec l I) (Vec l I) K :=
  Matrix.of fun y x => F.inv^Fintype.card I * χ F (dot (-y) x)

theorem fast_fin (F : Phase K l) (n : ℕ) :
    Fast F (l^n) n (chars F (Fin n)) := by
  induction n with
  | zero =>
    have he : chars F (Fin 0) = 1 := by
      ext y x
      have h : y=x := Subsingleton.elim .. 
      rw [chars,of_apply,Matrix.one_apply,ite_eq_left h,dot]
      simp [χ_zero]
    rw [he]
    exact fast_one F (plane_card ..).le
  | succ n ih =>
    let e : Plane l (n+1) ≃ ZMod l × Plane l n := (Fin.consEquiv fun _ => ZMod l).symm
    have h := ((fast_digit F).product ih (ZMod.card l).le (plane_card l n).le).reindex e e
    rw [← pow_succ',add_comm 1] at h
    have ht : (cartesian (digitMatrix F) (chars F (Fin n))).submatrix e e =
        chars F (Fin (n+1)) := by
      ext y x
      simp only [e,submatrix_apply,cartesian,of_apply,Fin.consEquiv_symm_apply,
        digitMatrix,chars,dot]
      rw [Fin.sum_univ_succ (fun i => y i*x i),χ_add]
      rfl
    rwa [ht] at h

variable [Fintype I] [DecidableEq I]

theorem chars_mulVec (F : Phase K l) (x : Vec l I → K) : (chars F I).mulVec x = dft F x := rfl

theorem dual_mulVec (F : Phase K l) (x : Vec l I → K) : (dual F I).mulVec x = idft F x := by
  funext y
  simp only [dual,Matrix.mulVec,dotProduct,of_apply,idft,dft,mul_sum,mul_assoc]

theorem dual_chars (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    dual F I * chars F I = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,chars_mulVec,dual_mulVec,idft_dft,one_mulVec]

theorem chars_dual (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    chars F I * dual F I = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,dual_mulVec,chars_mulVec,dft_idft,one_mulVec]

theorem fast_chars (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    Fast F (l^Fintype.card I) (Fintype.card I) (chars F I) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let u : Vec l I ≃ Plane l (Fintype.card I) := e.arrowCongr (Equiv.refl _)
  have h := (fast_fin F _).reindex u u
  have ht : (chars F (Fin (Fintype.card I))).submatrix u u = chars F I := by
    ext y x
    change χ F (dot (u y) (u x)) = χ F (dot y x)
    exact congrArg (χ F) (Equiv.sum_comp e.symm (fun i => y i*x i))
  rwa [ht] at h

theorem fast_dual (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    Fast F (l^Fintype.card I) (Fintype.card I) (dual F I) := by
  let neg := Equiv.neg (Vec l I)
  let id := Equiv.refl (Vec l I)
  have h1 := (fast_chars F I).reindex neg id
  have h2 := fast_diagonal F (fun _ : Vec l I => F.inv^Fintype.card I) (vec_card l I).le
  have h := h2.mul h1
  have ht : diagonal (fun _ : Vec l I => F.inv^Fintype.card I) *
      (chars F I).submatrix neg id = dual F I := by
    ext y x
    rw [diagonal_mul]
    rfl
  rwa [ht,zero_add] at h

end BSV2.Appendix
