import BSV2.GenGroupRadix

/-! The complete local group matrix is now a directly addressable
sequence of ticks. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

theorem tape [Fact (1<b)] (cj : Calc Γ (fun x => (j x).val)) :
    Tape (h.book j cj) E (fun x => 186*n x)
      (fun x => ((h.part x).pieces (M x) (Z x) (j x)).mulVec) := by
  obtain ⟨D,hD⟩ := positions h.count h.small h.deep j cj
  let R x := sub (h.part x) (M x) (j x)
  let L : Axes (N:=h.arity j) (I:=fun x => (h.part x).In (j x)) R Q := fun x i =>
    ((M x).axisPhase (Z x) i.val).forwardMatrix
  apply tensor (E:=E) D R (h.arity_calc j cj) (h.arity_short j) L
    (fun x => (h.part x).size (j x)) h.clock h.nonzero
  let t := Request.into Γ D.size
  exact h.issue t (i:=fun u => (D.nextKey u).val) (hD t D.next_calc)

end Bundle.Kit

end BSV2.RAM.Gen
