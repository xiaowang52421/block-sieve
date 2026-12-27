import BSV2.AppendixFrame

/-! Concrete operators Q_j^a and the target spectral product on all Axes. -/
namespace BSV2.Appendix
open Matrix Finset
variable {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]
  {l M : ℕ} [Fact l.Prime] (F : Phase K l)

def axisKernel (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] (u : Input l M) :=
  if u.2=0 then (1 : Matrix (Frame l M I) (Frame l M I) K)
  else (cartesian (1 : Matrix (Duo l (Other u.1)) (Duo l (Other u.1)) K)
    (chirp F (Option I) u.2)).submatrix (extractDigits l I u.1) (extractDigits l I u.1)

def allKernel (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] :=
  (chirp F (All M I) 1).submatrix (halves l M I) (halves l M I)

theorem axis_eigen (u : Input l M) :
    Eigen (full F M I) (axisKernel F I u) (fun x => feature F (frequency x) u) := by
  by_cases h : u.2=0
  · rw [axisKernel,ite_eq_left h]
    simp only [feature,h,zero_mul,χ_zero]
    exact Eigen.identity _
  rw [axisKernel,ite_eq_right h,full_split F u.1]
  have hu := ((chirp_eigen (I:=Option I) F h).extend_left
    (paired F (Other u.1))).reindex (extractDigits l I u.1)
  simpa only [Function.comp_def,active_dot,feature] using hu

omit [DecidableEq I] in
theorem frequency_total (hm : (M:ZMod l) = 1) (x : Frame l M I) :
    (∑ j, frequency x j) = dot (halves l M I x).1 (halves l M I x).2 := by
  change _ = dot (glue l (Fin M) I x.1) (glue l (Fin M) I x.2)
  simp only [frequency,dot_glue,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,hm,one_mul]
  rfl

theorem all_eigen (hm : (M:ZMod l)=1) :
    Eigen (full F M I) (allKernel F M I) (fun x => phaseProduct F (frequency x)) := by
  rw [full_paired,allKernel]
  have hu := (chirp_eigen (I:=All M I) F (one_ne_zero : (1:ZMod l) ≠ 0)).reindex
    (halves l M I)
  simpa only [Function.comp_def,one_mul,phaseProduct,frequency_total hm] using hu

def spectrum (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (hm : (M:ZMod l)=1) : Spectrum F (Frame l M I) M where
  S := full F M I
  U := back F M I
  op := axisKernel F I
  goal := allKernel F M I
  key := frequency
  left := by rw [full,back,submatrix_mul_equiv,dual_chars,submatrix_one_equiv]
  right := by rw [full,back,submatrix_mul_equiv,chars_dual,submatrix_one_equiv]
  op_law := axis_eigen F
  goal_law := all_eigen F hm

end BSV2.Appendix
