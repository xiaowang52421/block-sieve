import BSV2.LunaSelectScalarChunks
import BSV2.LunaMovesScalarTranspose
import BSV2.LunaScaleGenericBounds
import BSV2.RAMBroadcast

/-! Expand every simultaneous word lane into its own base-ring circuit. The same net gives both orientations, including zero extensions of the transpose. -/
namespace BSV2.RAM.GridRun
open SparseCount Coding Row Finset Tensor Tensor.Padding
open Boundary (lanes chunks)
open Appendix.Gen.Emit.Bank Cost Filter
noncomputable section
variable {g p ν b e r h L n t k : ℕ} {α K : ℝ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def Both {R : Type} [CommRing R] (r : ℕ) (A : Row.Op I e R) (S : Finset (Address I))
    (cost : ℝ) :=
  ∃ Q : Net R (Fin r × Cell I e) (Fin r × Cell I e), (Q.size:ℝ) ≤ cost ∧
    (Q.transpose.size:ℝ) ≤ 3*cost ∧
    (∀ x : Fin r × Cell I e → R, (∀ j i, i.1 ∉ S → x (j,i) = 0) →
      ∀ j i, Q.run x (j,i) = A.mulVec (fun u => x (j,u)) i) ∧
    (∀ x : Fin r × Cell I e → R, ∀ j i, Q.transpose.run x (j,i) =
      if i.1 ∈ S then A.transpose.mulVec (fun u => x (j,u)) i else 0)

theorem scalar_of_packed [NeZero b] {R : Type} [CommRing R]
    {A : Row.Op I e R} {S : Finset (Address I)} {cost : ℝ}
    (h₁ : Feasible (batch (chunks r (lanes b (H n))) (atInput A S)) t)
    (h₂ : 4*sweep (Fintype.card (Address I)) e r b (H n) ≤ t)
    (h₃ : (t:ℝ)*(H n:ℝ) ≤ cost) : Both r A S cost := by
  obtain ⟨P,hP,hg⟩ := h₁
  have hc : Fintype.card (Fin (chunks r (lanes b (H n))) × Cell I e) ≤ t := by
    have hc := sweep_room e r b (H n) (Fintype.card (Address I))
    simp only [Fintype.card_prod,Fintype.card_fin] at hc ⊢
    exact hc.trans h₂
  have ht : P.transpose.size ≤ 3*t := by rw [Net.transpose_size]; omega
  obtain ⟨Q,hQ,hs,hu⟩ := batch_chunks_unroll P hP
  have hl := Planes.lanes_height n b
  refine ⟨Q,?_,?_,luna_batch_atInput_forward A S Q hQ,luna_batch_atInput_transpose A S Q hQ⟩
  · apply le_trans _ h₃
    exact_mod_cast hs.trans ((Nat.mul_le_mul hl hg).trans_eq (Nat.mul_comm _ _))
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 3))
    have h4 := hu.trans (Nat.mul_le_mul hl ht)
    rw [show H n*(3*t) = 3*(t*H n) by ring] at h4
    exact_mod_cast h4

end

end BSV2.RAM.GridRun
