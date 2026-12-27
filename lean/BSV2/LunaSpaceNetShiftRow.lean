import BSV2.LunaSpaceNetShiftBase

/-! The row network and its mathematical interpretation shift together. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Product.Tape.Fixed Appendix.Gen.Emit SparseCount Tensor
noncomputable section

theorem atBase_add (a c : ℕ) (w : Mem) :
    Flat.atBase c (Flat.atBase a w) = Flat.atBase (a+c) w := by
  funext i
  exact congrArg w (Nat.add_assoc a c i).symm

theorem rowMap_shift (b e a c : ℕ) (w : Mem) :
    rowMap b e c (Flat.atBase a w) = rowMap b e (a+c) w := by
  simp only [rowMap,atBase_add,Nat.add_assoc]

theorem rowNet_shift (b e a c : ℕ) (w : Mem) :
    rowNet b e c (Flat.atBase a w) = rowNet b e (a+c) w := by
  simp only [rowNet,atBase_add,Nat.add_assoc]

variable {b G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {B : PowerVec (ZMod b) K e} {C : Radix.Letters I} {T : ∀ i, Sync.Tick K (I i)}
  {a c : ℕ} {w : Mem} {y : Address I}

theorem row_shift (h : Row B C T y (a+c) w) : Row B C T y c (Flat.atBase a w) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄⟩
  refine ⟨h₀,?_,?_,?_,?_⟩
  · simpa only [rowMap_shift,Nat.add_assoc] using h₁
  · simpa only [rowMap_shift,Nat.add_assoc] using h₂
  · simpa only [rowMap_shift,rowNet_shift,Nat.add_assoc] using h₃
  · simpa only [rowNet_shift,Nat.add_assoc] using h₄

theorem monoList_shift (h : MonoList B C T (a+c) w) : MonoList B C T c (Flat.atBase a w) := by
  intro y
  have hy := h y
  have he : loc C e (a+c) y = a+loc C e c y := by simp only [loc,Nat.add_assoc]
  rw [he] at hy
  exact row_shift hy

end
end BSV2.RAM.Gen.ListedGrid
