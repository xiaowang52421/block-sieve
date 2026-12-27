import BSV2.PolyTapeRounds

/-! The schedule is an explicit function of the length, a fixed radix and a fixed inverse. Positive lengths use the exact level shapes of the convolution algorithm. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

def active (U : ℕ) := U+(1-U)

theorem active_eq (h : 0<U) : active U = U := by unfold active; omega

theorem active_pos (U : ℕ) : 0<active U := by unfold active; omega

theorem active_bits (U : ℕ) : bits (active U) = bits U := by
  by_cases h : 0<U
  · rw [active_eq h]
  · rw [show U=0 by omega]; decide

def lengthAt (l U i : ℕ) := Product.size l (active U) i

def segment (U : ℕ) := bits U+2

def front (l U t : ℕ) : Layer R :=
  downRound l (lengthAt l U (t/segment U)) (t%segment U)

def backLayer (l U : ℕ) (z : R) (t : ℕ) : Layer R :=
  upRound l (lengthAt l U (bits U-1-t/segment U)) z (t%segment U)

def circuit (l : ℕ) (z : R) (U : ℕ) : Plan R where
  width := width U
  depth := depth U
  front := front l U
  pairs := schoolPairs (width U) (lengthAt l U (bits U))
  back := backLayer l U z

theorem circuit_cost (l : ℕ) (z : R) (U : ℕ) :
    (circuit l z U).cost ≤ 2^67*U*(bits U)^34 := gate_bound U

theorem segment_pos (U : ℕ) : 0<segment U := by unfold segment; omega

theorem segment_index {t : ℕ} (i : ℕ) (ht : t<segment U) :
    (i*segment U+t)/segment U=i ∧ (i*segment U+t)%segment U=t := by
  rw [Nat.mul_comm i, Nat.mul_add_div (segment_pos U), Nat.div_eq_of_lt ht, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  exact ⟨rfl,rfl⟩

theorem run_front (hU : 0<U) (l i : ℕ) (x : ℕ → R) :
    run W (front l U) x ((i+1)*segment U) =
      run W (downRound l (Product.size l U i)) (run W (front l U) x (i*segment U))
        (segment U) := by
  rw [Nat.succ_mul,run_add]
  apply run_congr
  intro t ht
  rw [front,(segment_index i ht).1,(segment_index i ht).2,lengthAt,active_eq hU]

theorem run_back (hU : 0<U) (l i : ℕ) (z : R) (x : ℕ → R) :
    run W (backLayer l U z) x ((i+1)*segment U) =
      run W (upRound l (Product.size l U (bits U-1-i)) z)
        (run W (backLayer l U z) x (i*segment U)) (segment U) := by
  rw [Nat.succ_mul,run_add]
  apply run_congr
  intro t ht
  rw [backLayer,(segment_index i ht).1,(segment_index i ht).2,lengthAt,active_eq hU]

end BSV2.Appendix.Product.Tape
