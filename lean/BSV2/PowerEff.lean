import BSV2.AppendixTensor
import BSV2.Families

/-! Fixed square matrices with a linear circuit bound on every tensor power.
All costs count binary weighted additions, including multiplication by constants. -/
namespace BSV2.Kernel
open Finset Matrix Appendix
variable {R X Y : Type} [CommRing R] [Fintype X] [Fintype Y] {α : ℝ} {l : ℕ}

def Efficient (α : ℝ) (A : Matrix X X R) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∃ u : ℕ, Feasible (power A t).mulVec u ∧
    (u:ℝ) ≤ C*((Fintype.card X:ℝ)^t)*((t:ℝ)+1)^α

namespace Efficient
variable {A B : Matrix X X R}

theorem mul (ha : Efficient α A) (hb : Efficient α B) : Efficient α (A*B) := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨D,hD,g⟩ := hb
  refine ⟨D+C,by positivity,fun t => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h t
  obtain ⟨v,hv,hv'⟩ := g t
  refine ⟨v+u,(hv.seq hu).congr (fun x i => congrFun (power_mulVec A B t x).symm i),?_⟩
  rw [Nat.cast_add,add_mul,add_mul]
  exact add_le_add hv' hu'

theorem reindex (ha : Efficient α A) (r s : Y ≃ X) :
    Efficient α (A.submatrix r s) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h t
  rw [power_submatrix,Fintype.card_congr r]
  exact ⟨u,((hu.input (columnsEquiv s t).symm).post (columnsEquiv r t)).congr
    (fun x y => congrFun (submatrix_mulVec_equiv _ x _ _).symm y),hu'⟩

theorem diag [DecidableEq X] (hα : 0 ≤ α) (v : X → R) : Efficient α (diagonal v) := by
  refine ⟨1,by norm_num,fun t => ?_⟩
  rw [power_diagonal]
  let coeff (y : Columns t X) := ∏ i, v (y i)
  have h := (Feasible.permute (R:=R) (id : Columns t X → Columns t X)).mul coeff
  rw [zero_add,Fintype.card_pi_const] at h
  refine ⟨_, h.congr (fun x i => by rw [mulVec_diagonal];rfl),?_⟩
  rw [one_mul,Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) hα)

theorem one [DecidableEq X] (hα : 0 ≤ α) : Efficient α (1 : Matrix X X R) :=
  diag hα (fun _ => 1)

end Efficient

def phaseMatrix (l : ℕ) (z : R) := Matrix.of (fun i j : Fin l => z^(i.val*j.val))

theorem ofCheap {z : R} (h : Cheap l z α) : Efficient α (phaseMatrix l z) := by
  obtain ⟨w,h,C,hC,hc⟩ := h
  refine ⟨C,hC,fun t => ⟨w t,h t,?_⟩⟩
  rw [Fintype.card_fin]
  exact hc t

end BSV2.Kernel
