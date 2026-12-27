import BSV2.ListedGridMono
import BSV2.LunaMovesNetStack

/-! Assemble the physical monomial rows in radial code order. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
noncomputable section
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

def monoNet (b e : ℕ) (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (N : ℕ → Net (ZMod b) (Fin e) (Fin e)) : Net (ZMod b) (Address I × Fin e) (Address I × Fin e) :=
  (Net.collectFin (fun j : Fin (Fintype.card (Address I)) =>
    (N (loc C e a ((Radix.code C).symm j)+1)).pre
      (wire C (w (loc C e a ((Radix.code C).symm j)))))).post
    (fun p : Address I × Fin e => ⟨Radix.code C p.1,p.2⟩)

theorem run_monoNet {b e : ℕ} (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (N : ℕ → Net (ZMod b) (Fin e) (Fin e))
    (h : ∀ y, (N (loc C e a y+1)).run = rowMap b e (loc C e a y+1) w) :
    (monoNet b e C a w N).run = applyMono b e C a w := by
  funext v p
  simp only [monoNet,Net.run_post,Function.comp_apply,Net.run_collectFin,Net.run_pre,
    Equiv.symm_apply_apply,h,applyMono]

theorem size_monoNet {b e : ℕ} (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (N : ℕ → Net (ZMod b) (Fin e) (Fin e))
    (h : ∀ y, (N (loc C e a y+1)).size ≤ rowCount e) :
    (monoNet b e C a w N).size ≤ Fintype.card (Address I)*rowCount e := by
  unfold monoNet
  rw [Net.size_post,Net.size_collectFin]
  calc
    _ ≤ ∑ _j : Fin (Fintype.card (Address I)), rowCount e :=
      Finset.sum_le_sum fun j _ => by simpa only [Net.size_pre] using h ((Radix.code C).symm j)
    _ = _ := by simp

end
end BSV2.RAM.Gen.ListedGrid

