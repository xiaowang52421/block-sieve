import BSV2.BinaryPivot

/-! In residue characteristic two, a ninth root supplies the units for a
three-coordinate Fourier conjugation. No division by 2 is performed. -/
namespace BSV2.Kernel
open Finset Matrix Appendix
variable {R : Type} [CommRing R] {α : ℝ} {t u v z : R}

def three (a b : R) (i : Fin 3) : R := if i=0 then 1 else if i=1 then a else b

def turn (F : Phase R 3) (a b : R) :=
  F.backwardMatrix * diagonal (three a b) * F.forwardMatrix

theorem turn_pair (F : Phase R 3) (hv : t*v=1) (hz : u*z=1) :
    turn F t u * turn F v z = 1 := by
  apply conjugate_pair F.inverse_product
  rw [diagonal_mul_diagonal]
  have he : (fun i => three t u i * three v z i) = fun _ => 1 := by
    funext i
    unfold three
    split_ifs <;> simp [hv,hz]
  rw [he]
  rfl

theorem turn_pivot (F : Phase R 3) (t u : R) :
    turn F t u 0 0 = F.inv*(1+t+u) := by
  have h1 (i : Fin 3) : F.forwardMatrix i 0 = 1 := by
    simp [Phase.forwardMatrix,Phase.χ]
  have h2 (i : Fin 3) : F.backwardMatrix 0 i = F.inv := by
    change F.inv * F.χ i.val 3 = _
    rw [F.χ_period,mul_one]
  rw [turn,Matrix.mul_apply]
  simp only [mul_diagonal,h1,h2,mul_one,Fin.sum_univ_three]
  norm_num [three]
  ring

theorem nine_units (G : Phase R 9) : IsUnit G.root ∧ IsUnit (G.root-1) ∧
    IsUnit (-(1+G.root)) ∧ IsUnit (1+G.root+G.root^2) := by
  have h₁ := G.sep 1 (by decide) (by decide)
  rw [pow_one] at h₁
  have h₂ := G.sep 2 (by decide) (by decide)
  rw [show G.root^2-1=(1+G.root)*(G.root-1) by ring] at h₂
  have h₃ := G.sep 3 (by decide) (by decide)
  rw [show G.root^3-1=(1+G.root+G.root^2)*(G.root-1) by ring] at h₃
  exact ⟨IsUnit.of_pow_eq_one G.periodic (by decide),h₁,(isUnit_of_mul_isUnit_left h₂).neg,
    isUnit_of_mul_isUnit_left h₃⟩

theorem turn_unit (F : Phase R 3) (hv : t*v=1) (hz : -(1+t)*z=1)
    (ht : IsUnit (1+t+t^2)) : IsUnit (turn F v z 0 0) := by
  have h₁ : IsUnit F.inv :=
    isUnit_of_mul_isUnit_left (show IsUnit (F.inv*(3:ℕ)) by rw [F.scale];exact isUnit_one)
  have he : (1+v+z)*(t*(1+t)) = 1+t+t^2 := by linear_combination (1+t)*hv - t*hz
  rw [turn_pivot]
  exact h₁.mul (isUnit_of_mul_isUnit_left (he.symm ▸ ht))

theorem unit_column {M N : Matrix (Fin 3) (Fin 3) R} (hloc : Sync.Local R)
    (h : M*N=1) (hz : M 0 0 = 0) : ∃ j, j ≠ 0 ∧ IsUnit (M j 0) := by
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) R => A 0 0) (mul_eq_one_comm.mp h)
  simp only [Matrix.mul_apply,Fin.sum_univ_three,hz,mul_zero,zero_add,Matrix.one_apply,
    ite_true] at he
  rcases hloc (-(N 0 1 * M 1 0)) with h₁|h₂
  · exact ⟨1,by decide,isUnit_of_mul_isUnit_right ((IsUnit.neg_iff _).mp h₁)⟩
  · rw [show 1+-(N 0 1 * M 1 0) = N 0 2 * M 2 0 by linear_combination -he] at h₂
    exact ⟨2,by decide,isUnit_of_mul_isUnit_right h₂⟩

theorem ternary (hα : 0 ≤ α) (hloc : Sync.Local R) (G : Phase R 9)
    (F : Phase R 3) (h : Cheap 3 F.root α) :
    Efficient α (elementary (0:Fin 3) 1 (1:R)) := by
  have hf : Efficient α F.forwardMatrix := ofCheap h
  have hb := backward_eff F hα hf
  have he (a b : R) : Efficient α (turn F a b) :=
    (hb.mul (Efficient.diag hα _)).mul hf
  obtain ⟨ht,ha,hu,h₃⟩ := nine_units G
  obtain ⟨v,hv⟩ := ht.exists_right_inv
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  have hm := turn_pair F hv hz
  have h0 : turn F G.root (-(1+G.root)) 0 0 = 0 := by rw [turn_pivot,add_neg_cancel,mul_zero]
  obtain ⟨j,hj,hj'⟩ := unit_column hloc hm h0
  exact relocate (synthesize hα (he _ _) (he _ _) hm hj h0 hj' (turn_unit F hv hz h₃)
    ht ha) hj (by decide)

end BSV2.Kernel
