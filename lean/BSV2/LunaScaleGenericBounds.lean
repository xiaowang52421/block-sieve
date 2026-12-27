import BSV2.LunaScaleGenericGrid

/-! The quantitative bounds in the original address space. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount Coding Row
variable {g p ν H ell b q K r h e a L d k c : ℕ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {E : Type} [CommRing E]
  [Algebra (ZMod (p^(ν+1))) E] {α : ℝ}
  (B : PowerVec (Scalar p ν) E e) (ps : List (Piece I E))

theorem grid_bound_any (henv : Environment (padded g) p H ell b r e α)
    (hq : 90 ≤ q) (hh : h ≤ H) (hl : Large H ell ps.length K)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I))
    (hb : Boundary.slotBits b ≤ ell) (hD : ps.length ≤ ell^d) (hk : exponent (q+2) d ≤ k) :
    (fee B (ps.map (padPiece (G:=padded g))) H ell h L r b q K
      (support (G:=padded g) S) α : ℝ)*H ≤
      (((k+1)*ell^k:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile H α h := by
  classical
  have hg := padded_cover g
  have hs : (support (G:=padded g) S).card*2^h ≤
      Fintype.card (Address (Axis I : Fin (padded g) → Type)) := by
    rw [support_card hg, volume hg]
    exact hS
  simpa only [List.length_map, volume hg] using
    (grid_bound B (ps.map (padPiece (G:=padded g))) henv hq hh
      (by simpa only [List.length_map] using hl) he hL
      (support (G:=padded g) S) hs hb (by simpa only [List.length_map] using hD) hk)

theorem grid_setup_any (henv : Environment (padded g) p H ell b r e α)
    (hq : 90 ≤ q) (hell : ell ≤ H) (hp : p ≤ H) (hH : 2048 ≤ H)
    (hD : ps.length ≤ ell^d) :
    constructCost B (ps.map (padPiece (G:=padded g))) H ell h L q c α ≤
      Fintype.card (Address I)*(localSize H e L)^(generationExponent (q+2) d c) := by
  simpa only [List.length_map, volume (padded_cover g)] using
    (grid_setup B (ps.map (padPiece (G:=padded g))) henv hq hell hp hH
      (by simpa only [List.length_map] using hD) h L c)

end BSV2.Tensor.Padding
