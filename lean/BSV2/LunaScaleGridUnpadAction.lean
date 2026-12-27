import BSV2.LunaScaleGridUnpadProduct
import BSV2.AppendixScaleChainMath

/-! Expand in the same power basis on both grids, then relabel the
base-ring action, including its transpose. -/
namespace BSV2.RAM.GridRun.Input
open Polynomial AdjoinRoot BSV2.Tensor BSV2.Tensor.Padding BSV2.SparseCount BSV2.Sync
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
noncomputable section
variable {p d : ℕ}

theorem padGrid_expanded (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (W : PowerVec (ZMod (p^(d+1))) (AdjoinRoot x.Q) x.U)
    (y z : Address (x.padGrid ps).I × Fin x.U) :
    W.expandMatrix (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks))) y z =
      W.expandMatrix (product (chain ps))
        (lowerPoint (padded_cover x.G) y.1,y.2) (lowerPoint (padded_cover x.G) z.1,z.2) := by
  change W.rho (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks)) y.1 z.1)
      y.2 z.2 = W.rho (product (chain ps) (lowerPoint (padded_cover x.G) y.1)
        (lowerPoint (padded_cover x.G) z.1)) y.2 z.2
  exact congrArg (fun a : AdjoinRoot x.Q => W.rho a y.2 z.2) (padGrid_product x ps y.1 z.1)

private theorem mulVec_pull {A B R : Type} [Fintype A] [Fintype B] [Semiring R]
    (e : A ≃ B) (M : Matrix A A R) (N : Matrix B B R)
    (h : ∀ a b, M a b = N (e a) (e b)) (v : B → R) (y : A) :
    M.mulVec (v ∘ e) y = N.mulVec v (e y) := by
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp e (fun z => N (e y) z * v z)]
  exact Finset.sum_congr rfl fun z _ => congrArg (fun a => a * v (e z)) (h y z)

theorem padGrid_action (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (W : PowerVec (ZMod (p^(d+1))) (AdjoinRoot x.Q) x.U) (rev : Bool)
    (v : Address x.I × Fin x.U → ZMod (p^(d+1)))
    (y : Address (x.padGrid ps).I × Fin x.U) :
    (oriented rev (W.expandMatrix
      (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks))))).mulVec
        (fun z => v (lowerPoint (padded_cover x.G) z.1,z.2)) y =
      (oriented rev (W.expandMatrix (product (chain ps)))).mulVec v
        (lowerPoint (padded_cover x.G) y.1,y.2) := by
  let e : (Address (x.padGrid ps).I × Fin x.U) ≃ (Address x.I × Fin x.U) :=
    (addressEquiv (I:=x.I) (padded_cover x.G)).symm.prodCongr (Equiv.refl _)
  have h (a b : Address (x.padGrid ps).I × Fin x.U) :
      W.expandMatrix (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks))) a b =
        W.expandMatrix (product (chain ps)) (e a) (e b) := padGrid_expanded x ps W a b
  have hr (a b : Address (x.padGrid ps).I × Fin x.U) :
      (oriented rev (W.expandMatrix
        (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks))))) a b =
        (oriented rev (W.expandMatrix (product (chain ps)))) (e a) (e b) := by
    cases rev
    · exact h a b
    · exact h b a
  exact mulVec_pull e _ _ hr v y

end
end BSV2.RAM.GridRun.Input

