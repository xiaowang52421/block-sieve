import BSV2.GenGroupCompile
import BSV2.GenGridNumber

/-! A single forward address table converts the original order to
mixed-radix order. No inverse search over the global product is needed. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

noncomputable def index (x : A) : Fin (N x) ≃ Fin (Grid.total (h.grid x)) :=
  ((h.part x).label (M x)).trans (Radix.code (h.keys x))

noncomputable def indices (x : A) (v : ℕ) := if hv : v<N x then (h.index x ⟨v,hv⟩).val else 0

theorem label (t : Link Γ Δ f) (u : ∀ y, Fin (N (f y))) (cu : Calc Δ (fun y => (u y).val)) :
    (h.atlas.scope t).Point (fun y => (h.part (f y)).label (M (f y)) (u y)) := by
  intro C Θ g r i ci
  have q := (h.atlas.arity (t.trans r) (j:=i) ci).1
  apply ((cu.scope r).rem q (fun z => pos (sub (h.part _) (M _) (i z)))).congr
  intro z
  exact (reduce (h.part _) (M _) (u (g z)) (i z)).symm

theorem table (c : Calc Γ N) : Table Γ N h.indices := by
  intro B Δ f t v cv hv
  have w : Wide Γ.toFrame (fun x => Grid.total (h.grid x)) :=
    c.wide.congr (fun x => (h.total x).symm)
  have k := h.label t (fun y => ⟨v y,hv y⟩) cv
  apply (k.number (t.wide w)).congr
  intro y
  rw [indices,dite_eq_left (hv y)]
  rfl

end Bundle.Kit

end BSV2.RAM.Gen
