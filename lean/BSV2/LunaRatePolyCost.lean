import BSV2.LunaRatePolyCostLinear
import BSV2.LunaMovesPolyDotNet

/-! The bilinear network of a rectangular polynomial plan. -/
namespace BSV2.Appendix.Product.Tape
open Finset
variable {R : Type} [CommRing R]

def Plan.action (P : Plan R) (x y : Fin P.width → R) (o : Fin P.width) :=
  P.eval (fun i => if h : i < P.width then x ⟨i,h⟩ else 0)
    (fun i => if h : i < P.width then y ⟨i,h⟩ else 0) o.val

theorem Plan.action_eq (P : Plan R) (x y : Fin P.width → R) (o : Fin P.width) :
    P.action x y o =
      finiteRun P.width P.back P.depth
        (fun a => dotPairs P.width P.pairs
          (coefficient P.width (finiteRun P.width P.front P.depth x))
          (coefficient P.width (finiteRun P.width P.front P.depth y)) a.val) o := by
  have hs (z : Fin P.width → R) (a : ℕ) :
      source P.width (run P.width P.front (clip z) P.depth) a =
        source P.width (coefficient P.width (finiteRun P.width P.front P.depth z)) a := by
    by_cases ha : a < P.width
    · simp only [source,ha,ite_true,coefficient,dite_true,finiteRun]
    · simp only [source,ha,ite_false]
  change run P.width P.back
    (dotPairs P.width P.pairs
      (run P.width P.front (clip x) P.depth) (run P.width P.front (clip y) P.depth))
        P.depth o.val = _
  change _ = run P.width P.back (clip (fun a : Fin P.width => dotPairs P.width P.pairs
    (coefficient P.width (finiteRun P.width P.front P.depth x))
    (coefficient P.width (finiteRun P.width P.front P.depth y)) a.val)) P.depth o.val
  apply run_agree (n:=P.depth) ?_ o.val o.isLt
  intro a ha
  simp only [clip,ha,dite_true]
  unfold dotPairs
  apply sum_congr rfl
  intro j _
  rw [hs x,hs y]

theorem Plan.bilinear (P : Plan R) : Bilinear P.action P.cost := by
  have hf := run_feasible P.width P.front P.depth
  have hb := run_feasible P.width P.back P.depth
  have hd := dotPairs_bilinear (R:=R) P.width P.pairs
  refine ((hd.sandwich hf hf hb).congr ?_).mono ?_
  · intro x y o
    exact (P.action_eq x y o).symm
  · unfold Plan.cost
    exact le_of_eq (by ring)

end BSV2.Appendix.Product.Tape
