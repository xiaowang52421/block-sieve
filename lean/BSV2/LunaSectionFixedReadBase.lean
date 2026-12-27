import BSV2.PolyFixedBase
import BSV2.LunaSectionPolyReadSize
import BSV2.PolyTapeProduct

/-! The linear circuit with a pretransformed constant operand. -/
namespace BSV2.Appendix.Product.Tape.Fixed
variable {R : Type} [CommRing R]

def applyLinear (P : Plan R) (a x : ℕ → R) : ℕ → R :=
  run P.width P.back (dotPairs P.width P.pairs a (run P.width P.front x P.depth)) P.depth

theorem applyLinear_eval (P : Plan R) (y x : ℕ → R) :
    applyLinear P (run P.width P.front y P.depth) x = P.eval y x := rfl

end BSV2.Appendix.Product.Tape.Fixed