import BSV2.GenGroupKit
import BSV2.GenGroupLetters

/-! Calculate a group radix by multiplying the moduli of its
numbered positions. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

abbrev arity (x : A) := Fintype.card ((h.part x).Block (M x) (j x))

theorem arity_short : Short Γ.toFrame (h.arity j) :=
  (h.limit.raised 6).mono (fun x => Bundle.short (h.part x) (M x) (h.bound x) (j x))

theorem arity_calc (cj : Calc Γ (fun x => (j x).val)) : Calc Γ (h.arity j) := by
  obtain ⟨D,hD⟩ := positions h.count h.small h.deep j cj
  apply Bundle.product D (fun x => sub (h.part x) (M x) (j x)) (h.arity_short j)
  intro C Θ g t i hi
  obtain ⟨c,_,_⟩ := h.issue t (i:=fun y => (i y).val) (hD t hi)
  exact c

noncomputable def book (cj : Calc Γ (fun x => (j x).val)) :
    Book Γ (fun x => (h.part x).Block (M x) (j x)) :=
  letters (fun x => sub (h.part x) (M x) (j x)) (h.arity_calc j cj) (h.arity_short j)

end Bundle.Kit

end BSV2.RAM.Gen
