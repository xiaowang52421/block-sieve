import BSV2.LunaRateNetAdjBy
import BSV2.LunaRateNetAdjCells

namespace BSV2.RAM.Gen.ListedGrid

open BSV2.Appendix.Gen.Emit BSV2.SparseCount BSV2.Coding
variable {R : Type} [CommRing R] {G e V : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Transpose the grid circuit in mixed-radix cell order. -/
def reverseNet (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e)) :
    Net R (Cell I e) (Cell I e) := reverseBy (cellCode C e) P

@[simp] theorem size_reverseNet (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e)) :
    (reverseNet C P).size = 2*P.size + Grid.total I*e := size_reverseBy (cellCode C e) P

theorem run_reverseNet (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e))
    (M : Matrix (Cell I e) (Cell I e) R) (h : P.run = M.mulVec) :
    (reverseNet C P).run = M.transpose.mulVec := run_reverseBy (cellCode C e) P M h

def orientNet (rev : Bool) (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e)) :
    Net R (Cell I e) (Cell I e) := orientBy rev (cellCode C e) P

theorem run_orientNet (rev : Bool) (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e))
    (M : Matrix (Cell I e) (Cell I e) R) (h : P.run = M.mulVec) :
    (orientNet rev C P).run = (Tensor.VDense.orient rev M).mulVec :=
  run_orientBy rev (cellCode C e) P M h

theorem size_orientNet (rev : Bool) (C : Radix.Letters I) (P : Net R (Cell I e) (Cell I e)) :
    (orientNet rev C P).size ≤ 2*P.size + Grid.total I*e :=
  size_orientBy rev (cellCode C e) P

/-- A purely ordinal orientation, independent of the grid letters. -/
def ordinalOrient (rev : Bool) (P : Net R (Fin V × Fin e) (Fin V × Fin e)) :
    Net R (Fin V × Fin e) (Fin V × Fin e) := orientBy rev finProdFinEquiv P

theorem run_ordinalOrient (rev : Bool) (P : Net R (Fin V × Fin e) (Fin V × Fin e))
    (M : Matrix (Fin V × Fin e) (Fin V × Fin e) R) (h : P.run = M.mulVec) :
    (ordinalOrient rev P).run = (Tensor.VDense.orient rev M).mulVec :=
  run_orientBy rev finProdFinEquiv P M h

theorem size_ordinalOrient (rev : Bool) (P : Net R (Fin V × Fin e) (Fin V × Fin e)) :
    (ordinalOrient rev P).size ≤ 2*P.size + V*e :=
  size_orientBy rev finProdFinEquiv P

end BSV2.RAM.Gen.ListedGrid
