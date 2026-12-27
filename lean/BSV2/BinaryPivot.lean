import BSV2.FixedDFT

/-! A three-coordinate certificate for residue characteristic different from 2. -/
namespace BSV2.Kernel
open Finset Matrix Appendix
variable {R : Type} [CommRing R] {α : ℝ}

def twoPhase (u : R) (hu : u*2=1) : Phase R 2 where
  pos := by decide
  root := -1
  inv := u
  periodic := by ring
  sep := by
    intro i hi hi'
    rw [show i=1 by omega,pow_one,show (-1:R)-1 = -2 by ring]
    exact (isUnit_of_mul_isUnit_right (hu.symm ▸ isUnit_one : IsUnit (u*2))).neg
  scale := by simpa using hu

def headMap : Fin 3 ≃ Option (Fin 2) := finSuccEquiv' (2:Fin 3)
def tailMap : Fin 3 ≃ Option (Fin 2) := finSuccEquiv 2

def front2 (M : Matrix (Fin 2) (Fin 2) R) := (padded M).submatrix headMap headMap
def back2 (M : Matrix (Fin 2) (Fin 2) R) := (padded M).submatrix tailMap tailMap

def left2 (F : Phase R 2) :=
  front2 F.forwardMatrix * (scale (1:Fin 3) (-1) * back2 F.forwardMatrix) * front2 F.forwardMatrix
def right2 (F : Phase R 2) :=
  front2 F.backwardMatrix * (back2 F.backwardMatrix * scale (1:Fin 3) (-1)) * front2 F.backwardMatrix

theorem pair2 (F : Phase R 2) : left2 F * right2 F = 1 := by
  have hf := padded_renamed F.product_inverse headMap
  have hb := padded_renamed F.product_inverse tailMap
  have hs := scale_pair (1:Fin 3) (show (-1:R)*(-1)=1 by ring)
  rw [right2, mul_assoc]
  exact combine_pair (combine_pair hf (combine_pair hs hb)) hf

private theorem map_values :
    headMap 0 = some 0 ∧ headMap 1 = some 1 ∧ headMap 2 = none ∧
    tailMap 0 = none ∧ tailMap 1 = some 0 ∧ tailMap 2 = some 1 := by decide

theorem pivot2 (F : Phase R 2) (hr : F.root = -1) :
    left2 F 0 0 = 0 ∧ left2 F 2 0 = 1 ∧ right2 F 0 0 = F.inv^3 := by
  obtain ⟨a,b,c,d,e,f⟩ := map_values
  have hs : F.inv*2=1 := by simpa using F.scale
  norm_num [left2,right2,Matrix.mul_apply,Fin.sum_univ_three,scale,diagonal_apply,front2,back2,
    padded,a,b,c,d,e,f,Phase.forwardMatrix,Phase.backwardMatrix,Phase.χ,Phase.rev,hr]
  linear_combination -F.inv^2 * hs

theorem binary (hα : 0 ≤ α) (F : Phase R 2) (hr : F.root = -1)
    (h : Cheap 2 F.root α) :
    Efficient α (elementary (0:Fin 3) 1 (1:R)) := by
  have hf : Efficient α F.forwardMatrix := ofCheap h
  have hb := backward_eff F hα hf
  have hp := hf.pad hα
  have hq := hb.pad hα
  have he := scale_cost hα (1:Fin 3) (-1:R)
  have hl : Efficient α (left2 F) :=
    ((hp.reindex _ _).mul (he.mul (hp.reindex _ _))).mul (hp.reindex _ _)
  have ht : Efficient α (right2 F) :=
    ((hq.reindex _ _).mul ((hq.reindex _ _).mul he)).mul (hq.reindex _ _)
  obtain ⟨hz,hj,hn⟩ := pivot2 F hr
  have hs := F.scale
  norm_num only [Nat.cast_ofNat] at hs
  have ha : IsUnit (2:R) := isUnit_of_mul_isUnit_right (show IsUnit (F.inv*2) by rw [hs]; exact isUnit_one)
  have hu : IsUnit (F.inv) := isUnit_of_mul_isUnit_left (show IsUnit (F.inv*2) by rw [hs];exact isUnit_one)
  exact relocate (synthesize hα hl ht (pair2 F) (show (2:Fin 3) ≠ 0 by decide) hz
    (by rw [hj];exact isUnit_one) (by rw [hn];exact hu.pow _) ha
    (by rw [show (2:R)-1=1 by ring]; exact isUnit_one)) (by decide) (by decide)

end BSV2.Kernel
