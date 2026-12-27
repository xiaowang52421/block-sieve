import BSV2.LunaSectionGridPadBounds

/-! An empty tensor program can be represented by a single idle monomial
layer. The same convention is used for every input in a family. -/
namespace BSV2.Tensor
open Finset SparseCount
noncomputable section
variable {G : ℕ} {I : Fin G → Type} {E : Type} [CommRing E]

def idlePiece (I : Fin G → Type) (E : Type) [CommRing E] : Piece I E :=
  .mono (fun i => Mono.idle (I i) E)

def pieces1 : List (Piece I E) → List (Piece I E)
  | [] => [idlePiece I E]
  | p::ps => p::ps

theorem pieces1_length (ps : List (Piece I E)) : (pieces1 ps).length = max 1 ps.length := by
  cases ps with
  | nil => rfl
  | cons p ps => simp only [pieces1, List.length_cons]; omega

theorem pieces1_ne_nil (ps : List (Piece I E)) : pieces1 ps ≠ [] := by
  cases ps <;> simp [pieces1]

theorem pieces1_eq_self {ps : List (Piece I E)} (h : ps ≠ []) : pieces1 ps = ps := by
  cases ps with
  | nil => exact (h rfl).elim
  | cons p ps => rfl

theorem pieces1_length_le {ps : List (Piece I E)} {B : ℕ}
    (h : ps.length ≤ B) (hB : 0 < B) : (pieces1 ps).length ≤ B := by
  rw [pieces1_length]
  exact max_le hB h

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem chain_pieces1 (ps : List (Piece I E)) : chain (pieces1 ps) = chain ps := by
  cases ps with
  | nil =>
    funext i
    simp [pieces1, chain, factors, idlePiece, Mono.axes, Mono.idle_op]
  | cons p ps => rfl

end
end BSV2.Tensor