import BSV2.AppendixChirp

/-! One pair kernel costs two passes over its d axes. Conversely, the kernel
at a=1 gives the entire Fourier transform with only permutations and scalings. -/
namespace BSV2.Appendix
open Matrix Finset
variable {I K : Type} [CommRing K] {l : ℕ} [Fact l.Prime] {a : ZMod l}

def swapScale (I : Type) (ha : a ≠ 0) : Duo l I ≃ Duo l I where
  toFun z := (a⁻¹ • z.2,a⁻¹ • z.1)
  invFun z := (a • z.2,a • z.1)
  left_inv _ := Prod.ext (smul_inv_smul₀ ha _) (smul_inv_smul₀ ha _)
  right_inv _ := Prod.ext (inv_smul_smul₀ ha _) (inv_smul_smul₀ ha _)

variable [Fintype I] [DecidableEq I]

def sidePhase (F : Phase K l) (a : ZMod l) (z : Duo l I) :=
  χ F (-(a⁻¹ * dot z.1 z.2))

theorem chirp_factor (F : Phase K l) (ha : a ≠ 0) :
    chirp F I a = diagonal (fun y => F.inv^Fintype.card I * sidePhase F a y) *
      ((paired F I).submatrix (swapScale I ha) id * diagonal (sidePhase F a)) := by
  ext y x
  rw [diagonal_mul,mul_diagonal,submatrix_apply,paired_apply,chirp,of_apply]
  dsimp only [sidePhase,swapScale,Equiv.coe_fn_mk,id_eq]
  rw [mul_assoc (F.inv^_),← χ_add,← χ_add]
  congr 2
  rw [dot_sub_left,dot_sub,dot_sub,dot_scale_left,dot_scale_left,
      dot_comm y.2 x.1]
  ring

theorem fast_chirp (F : Phase K l) (ha : a ≠ 0) :
    Fast F (Fintype.card (Duo l I)) (2*Fintype.card I) (chirp F I a) := by
  have hs := (fast_paired (I:=I) F).reindex (swapScale I ha) (Equiv.refl _)
  have h1 := fast_diagonal F (fun y : Duo l I => F.inv^Fintype.card I * sidePhase F a y) le_rfl
  have h2 := fast_diagonal F (sidePhase (I:=I) F a) le_rfl
  rw [chirp_factor F ha]
  simpa only [zero_add,add_zero,Equiv.coe_refl] using h1.mul (hs.mul h2)

def undoPhase (F : Phase K l) (z : Duo l I) := χ F (dot z.1 z.2)

theorem undo_chirp (F : Phase K l) :
    paired F I =
      diagonal (fun y => (l:K)^Fintype.card I * undoPhase F y) *
      ((chirp F I 1).submatrix (Equiv.prodComm _ _) id * diagonal (undoPhase F)) := by
  ext y x
  rw [diagonal_mul,mul_diagonal,submatrix_apply,paired_apply,chirp,of_apply]
  dsimp only [undoPhase,Equiv.prodComm_apply,id_eq,Prod.fst_swap,Prod.snd_swap]
  rw [inv_one,one_mul]
  have he : dot y.1 x.1 + dot y.2 x.2 =
      dot y.1 y.2 + dot (x.1-y.2) (y.1-x.2) + dot x.1 x.2 := by
    rw [dot_sub_left,dot_sub,dot_sub,dot_comm x.1 y.1,dot_comm y.2 y.1]
    ring
  have hscale : F.inv^Fintype.card I * (l:K)^Fintype.card I = 1 := by
    rw [← mul_pow,F.scale,one_pow]
  rw [he,χ_add,χ_add]
  exact (one_mul _).symm.trans (by rw [← hscale]; ring)

end BSV2.Appendix
