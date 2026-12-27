import BSV2.Classical

/-! Sparse transform theorem on a concrete tensor product of elementary layers.
The hypotheses now concern only the small shear kernel and numerical dimensions. -/
namespace BSV2.Tensor
open SparseCount Coding Row Finset
open Boundary (lanes chunks)
variable {G p ν H ell b q K L r h e a d k : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {E : Type} [CommRing E]
  [Algebra (ZMod (p^(ν+1))) E] {α : ℝ} {u : ℕ → ℕ}

abbrev Scalar (p ν : ℕ) := ZMod (p^(ν+1))

structure Environment (G p H ell b r e : ℕ) (α : ℝ) : Prop where
  prime : p.Prime
  positive : 1 ≤ H
  upper : α ≤ 1
  lower : (1:ℝ)/2 ≤ α
  known : 16000 ≤ ell
  height : H < 2^ell
  rank : 1 ≤ e
  groups : 2^(ell^8) ≤ r
  axes : G ≤ 2*H
  dyadic : ∃ i, G=2^i
  mod : 2 ≤ b

theorem local_bounds (h : Environment G p H ell b r e α) (hq : 90 ≤ q) :
    Bounds G H ell e r b p (q+2) α (bound e ell q α) (evalBudget p) :=
  ⟨h.positive,by have := h.known;omega,h.height,h.axes,h.dyadic,h.rank,h.groups,
    h.mod,h.prime.two_le,h.lower,h.upper,dense_law (by have := h.known;omega)
      (by linarith [h.lower]),eval_law _ h.known h.height (by omega)⟩

variable (B : PowerVec (Scalar p ν) E e)
variable (ps : List (Piece I E))

noncomputable def itinerary := plans (ps.map (emit B))

theorem itinerary_length : (itinerary B ps).length = ps.length := by simp [itinerary,plans]

theorem legal : ∀ P ∈ itinerary B ps, P.Valid := valid_plans _

noncomputable def fee (H ell h L r b q K : ℕ) (S : Finset (Address I)) (α : ℝ) :=
  transform (bound e ell q α) (evalBudget p) (itinerary B ps) S H ell h e L r b p (q+2) K

noncomputable def constructCost (H ell h L q c : ℕ) (α : ℝ) :=
  generation (bound e ell q α) (evalBudget p) (itinerary B ps) H ell (b0 h ps.length ell) e L p (q+2) c

theorem actual_grid (henv : Environment G p H ell b r e α)
    (hq : 90 ≤ q) (hK : 2 ≤ K) (hA : CheapScale B a)
    (hu : HasShear (Scalar p ν) G u) (hk : KernelLaw G a α u)
    (hlen : ps.length*a ≤ ell^q) (hl : Large H ell ps.length K)
    (h L : ℕ) (S : Finset (Address I)) :
    Feasible (batch (chunks r (lanes b H))
      (atInput (B.expandMatrix (product (chain ps))) S))
      (fee B ps H ell h L r b q K S α) := by
  have ha : 0 ≤ α := by linarith [henv.lower]
  have h1 := scannable B hA hu hk ha ps hlen
  have h2 := full_cost B _ (dense_all B hA hu hk ha ps hlen)
  rw [← composite_eq] at h2 ⊢
  exact transform_gates henv.prime hK (by omega) (local_bounds henv hq)
    _ h1 h2 (by simpa [plans] using hl) h L S

theorem grid_bound (henv : Environment G p H ell b r e α)
    (hq : 90 ≤ q) (hh : h ≤ H) (hl : Large H ell ps.length K)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I))
    (hb : Boundary.slotBits b ≤ ell) (hD : ps.length ≤ ell^d)
    (hk : exponent (q+2) d ≤ k) :
    (fee B ps H ell h L r b q K S α:ℝ)*H ≤
      (((k+1)*ell^k:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile H α h := by
  apply transform_le (local_bounds henv hq) (legal B ps) hh _ he hL S hS hb _ hk
  · rwa [itinerary_length]
  · rwa [itinerary_length]

theorem grid_setup (henv : Environment G p H ell b r e α)
    (hq : 90 ≤ q) (hell : ell ≤ H) (hp : p ≤ H) (hH : 2048 ≤ H) (hD : ps.length ≤ ell^d)
    (h L c : ℕ) :
    constructCost B ps H ell h L q c α ≤
      Fintype.card (Address I)*(localSize H e L)^(generationExponent (q+2) d c) :=
  generation_le (local_bounds henv hq) hell hp hH (legal B ps)
    (by rw [itinerary_length];exact hD) _ _ _

end BSV2.Tensor

