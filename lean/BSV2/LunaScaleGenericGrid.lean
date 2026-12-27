import BSV2.LunaScaleGenericPiece
import BSV2.Relabel

/-! Apply the dyadic grid theorem to an arbitrary finite dependent family. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount Coding Row
open Boundary (lanes chunks)
variable {g G p ν H ell b q K r h e a L : ℕ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {E : Type} [CommRing E]
  [Algebra (ZMod (p^(ν+1))) E] {α : ℝ} {u : ℕ → ℕ}

theorem action_pad (hg : g ≤ G) (A : Family I E) (x : Address I → E)
    (y : Address (Axis I : Fin G → Type)) :
    (product (padFamily A)).mulVec (x ∘ lowerPoint hg) y =
      (product A).mulVec x (lowerPoint hg y) := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp (addressEquiv hg)]
  apply sum_congr rfl
  intro z _
  change product (padFamily A) y (liftPoint z) * x (lowerPoint hg (liftPoint z)) = _
  rw [product_pad hg, lower_lift]

theorem padded_env (hp : p.Prime) (hH : 1 ≤ H) (hu : g ≤ H) (ha : α ≤ 1)
    (ha' : (1:ℝ)/2 ≤ α) (he : 16000 ≤ ell) (hh : H < 2^ell) (hr : 1 ≤ e)
    (hs : 2^(ell^8) ≤ r) (hb : 2 ≤ b) :
    Environment (padded g) p H ell b r e α where
  prime := hp
  positive := hH
  upper := ha
  lower := ha'
  known := he
  height := hh
  rank := hr
  groups := hs
  axes := padded_le hH hu
  dyadic := ⟨Nat.clog 2 g, rfl⟩
  mod := hb

variable (B : PowerVec (Scalar p ν) E e)

theorem actual_grid_any (henv : Environment (padded g) p H ell b r e α)
    (hq : 90 ≤ q) (hK : 2 ≤ K) (hA : CheapScale B a)
    (hu : HasShear (Scalar p ν) (padded g) u) (hk : KernelLaw (padded g) a α u)
    (ps : List (Piece I E)) (hlen : ps.length*a ≤ ell^q) (hl : Large H ell ps.length K)
    (S : Finset (Address I)) :
    Feasible (batch (chunks r (lanes b H))
      (atInput (B.expandMatrix (product (chain ps))) S))
      (fee B (ps.map (padPiece (G:=padded g))) H ell h L r b q K
        (support (G:=padded g) S) α) := by
  classical
  have hg : g ≤ padded g := padded_cover g
  let f : Address I ≃ Address (Axis I : Fin (padded g) → Type) := addressEquiv hg
  have hh : ∀ i j, product (chain (ps.map (padPiece (G:=padded g)))) (f i) (f j) =
      product (chain ps) i j := by
    intro i j
    rw [product_chain_pad hg]
    change product (chain ps) (lowerPoint hg (liftPoint i)) (lowerPoint hg (liftPoint j)) = _
    rw [lower_lift, lower_lift]
  apply reindex_expanded B f hh S
  exact actual_grid B (ps.map (padPiece (G:=padded g))) henv hq hK hA hu hk
    (by simpa only [List.length_map] using hlen)
    (by simpa only [List.length_map] using hl) h L (support (G:=padded g) S)

end BSV2.Tensor.Padding

