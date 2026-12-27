import BSV2.Elementary

namespace BSV2.Kernel
open Finset Matrix Appendix
variable {R X : Type} [CommRing R] {l : ℕ} {α : ℝ}

def negIndex (hl : 0 < l) (i : Fin l) : Fin l := ⟨(l-i.val)%l,Nat.mod_lt _ hl⟩

theorem negIndex_inv (hl : 0 < l) : Function.Involutive (negIndex hl) := by
  intro i
  apply Fin.ext
  change (l-(l-i.val)%l)%l = i.val
  by_cases hi : i.val=0
  · simp [hi]
  · rw [Nat.mod_eq_of_lt (by omega : l-i.val < l),Nat.sub_sub_self i.isLt.le,
      Nat.mod_eq_of_lt i.isLt]

theorem backward_eff (F : Phase R l) (hα : 0 ≤ α) (h : Efficient α F.forwardMatrix) :
    Efficient α F.backwardMatrix := by
  let e := (negIndex_inv F.pos).toPerm
  have he : F.backwardMatrix = diagonal (fun _ => F.inv) *
      F.forwardMatrix.submatrix e (Equiv.refl _) := by
    ext i j
    rw [diagonal_mul,submatrix_apply]
    change F.inv * F.rev j.val i.val =
      F.inv * F.χ ((l-i.val)%l) j.val
    rw [F.χ_swap,F.χ_mod]
    rfl
  rw [he]
  exact (Efficient.diag hα _).mul (h.reindex _ _)

theorem padded_pair [Fintype X] [DecidableEq X] {M N : Matrix X X R} (h : M*N=1) :
    padded M * padded N = 1 := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_option]
  cases i <;> cases j <;> simp [padded,← Matrix.mul_apply,h,Matrix.one_apply]

theorem padded_renamed [Fintype X] [DecidableEq X] {M N : Matrix X X R} (h : M*N=1)
    {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ Option X) :
    (padded M).submatrix e e * (padded N).submatrix e e = 1 := by
  rw [submatrix_mul_equiv,padded_pair h,submatrix_one_equiv]

theorem conjugate_pair [Fintype X] [DecidableEq X] {M N A B : Matrix X X R}
    (h : M*N=1) (g : A*B=1) :
    M * A * N * (M * B * N) = 1 := by
  have hr := mul_eq_one_comm.mp h
  rw [mul_assoc,← mul_assoc N,← mul_assoc N, hr, one_mul,← mul_assoc,
    mul_assoc M A,g,mul_one,h]

theorem combine_pair [Fintype X] [DecidableEq X] {M N A B : Matrix X X R}
    (h : M*N=1) (g : A*B=1) : M * A * (B*N) = 1 := by
  rw [← mul_assoc,mul_assoc M A,g,mul_one,h]

end BSV2.Kernel
