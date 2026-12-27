import BSV2.LunaSectionFixedReadBase
import BSV2.LunaRatePolyCostLinear
import BSV2.LunaMovesPolyDotNet

/-! Gate count for the polynomial plan with one input fixed. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open Finset
variable {R : Type} [CommRing R]

theorem dot_fixed_cost (W : ℕ) (P : Pairs) (a : ℕ → R) :
    Feasible (fun (x : Fin W → R) (o : Fin W) => dotPairs W P a (clip x) o.val)
      (W*(2*2^32)) := by
  have h := (dotPairs_bilinear (R:=R) W P).fix_left (fun i => a i.val)
  apply h.congr
  intro x o
  have ha (i : ℕ) : source W (coefficient W (fun i : Fin W => a i.val)) i = source W a i := by
    by_cases hi : i < W <;> simp only [source,coefficient,hi,ite_true,ite_false,dite_true,dite_false]
  change dotPairs W P (coefficient W (fun i : Fin W => a i.val)) (coefficient W x) o.val = _
  unfold dotPairs
  apply sum_congr rfl
  intro j _
  rw [ha]
  rfl

theorem linear_cost (P : Plan R) (a : ℕ → R) :
    Feasible (fun (x : Fin P.width → R) (o : Fin P.width) => applyLinear P a (clip x) o.val)
      P.cost := by
  have hf := run_feasible P.width P.front P.depth
  have hd := dot_fixed_cost P.width P.pairs a
  have hb := run_feasible P.width P.back P.depth
  have hs (x : Fin P.width → R) (i : ℕ) :
      source P.width (clip (finiteRun P.width P.front P.depth x)) i =
        source P.width (run P.width P.front (clip x) P.depth) i := by
    by_cases hi : i < P.width <;>
      simp only [source,clip,finiteRun,hi,ite_true,ite_false,dite_true,dite_false]
  have he (x : Fin P.width → R) (o : Fin P.width) :
      finiteRun P.width P.back P.depth
        (fun i => dotPairs P.width P.pairs a
          (clip (finiteRun P.width P.front P.depth x)) i.val) o =
      applyLinear P a (clip x) o.val := by
    change run P.width P.back (clip (fun i : Fin P.width => dotPairs P.width P.pairs a
      (clip (finiteRun P.width P.front P.depth x)) i.val)) P.depth o.val =
        run P.width P.back (dotPairs P.width P.pairs a
          (run P.width P.front (clip x) P.depth)) P.depth o.val
    apply run_agree (n:=P.depth) ?_ o.val o.isLt
    intro i hi
    simp only [clip,hi,dite_true]
    unfold dotPairs
    apply sum_congr rfl
    intro j _
    rw [hs x]
  refine (((hf.seq hd).seq hb).congr he).mono ?_
  unfold Plan.cost
  calc
    _ ≤ P.depth*(P.width*6) + P.width*(2*2^32) + P.depth*(P.width*6) +
        P.depth*(P.width*6) := Nat.le_add_right ..
    _ = _ := by ring

end BSV2.Appendix.Product.Tape.Fixed

