import BSV2.Dense
import BSV2.AppendixGridMirrorScan

/-! The reversed shear uses the reversed matching. Its expanded matrix
is the base-ring transpose, since shear entries are zero or one. -/
namespace BSV2.RAM.Main.Job.WideJob
open Finset SparseCount Tensor
open BSV2.Appendix.Gen.Emit.Grid.Clock (pairs)
open BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror (flip orient signs_orient transpose_pair weights)
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable section

theorem section_expand_transpose (W : PowerVec R E e) {X : Type} (M : Matrix X X E)
    (hm : ∀ x y, M x y = 0 ∨ M x y = 1) :
    (W.expandMatrix M).transpose = W.expandMatrix M.transpose := by
  ext i j
  change W.rho (M j.1 i.1) j.2 i.2 = W.rho (M j.1 i.1) i.2 j.2
  rcases hm j.1 i.1 with h | h
  · rw [h, W.rho_zero, W.rho_zero]
  · rw [h, W.rho_one, W.rho_one]
    simp only [eq_comm (a:=j.2) (b:=i.2)]

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem section_pair_binary (P : Pairs I) (x y : Address I) :
    Tensor.product (Tensor.pairFamily (E:=E) P) x y = 0 ∨
      Tensor.product (Tensor.pairFamily (E:=E) P) x y = 1 := by
  classical
  by_cases h : ∀ i, Tensor.pairEntry (P i) (x i) (y i)
  · right
    simp [Tensor.product_apply, Tensor.pairFamily, Tensor.pairOp, h]
  · left
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Tensor.product_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [Tensor.pairFamily, Tensor.pairOp, hi])

theorem section_pair_flip (M : ∀ i, Sync.Match (I i)) :
    Tensor.product (Tensor.pairFamily (E:=E) (fun i => (flip (M i)).paired)) =
      (Tensor.product (Tensor.pairFamily (E:=E) (fun i => (M i).paired))).transpose := by
  apply Matrix.ext
  intro x y
  simp only [Tensor.product_apply, Tensor.pairFamily, Matrix.transpose_apply, transpose_pair]

def sectionReverseShear (W : PowerVec R E e) (M : ∀ i, Sync.Match (I i)) : Row.Step I e R :=
  Tensor.shearStep (fun i => (flip (M i)).paired) W

theorem sectionReverseShear_act (W : PowerVec R E e) (M : ∀ i, Sync.Match (I i)) :
    (sectionReverseShear W M).act =
      (Tensor.emit W (.shear (fun i => (M i).paired))).act.transpose := by
  change W.expandMatrix (Tensor.product (Tensor.pairFamily (fun i => (flip (M i)).paired))) =
    (W.expandMatrix (Tensor.product (Tensor.pairFamily (fun i => (M i).paired)))).transpose
  rw [section_pair_flip, ← section_expand_transpose W _ (section_pair_binary _)]

theorem sectionReverseShear_weight (W : PowerVec R E e) (M : ∀ i, Sync.Match (I i)) :
    (sectionReverseShear W M).plan.w = weights M true :=
  signs_orient true M

end
end BSV2.RAM.Main.Job.WideJob


