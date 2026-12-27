import BSV2.LunaReachGenericSchedule
import BSV2.GenGridVisible

/-! A list of tensor pieces at each input can be queried through a local
row table. Its three columns supply the source, scalar and optional mate
for the requested layer and axis. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync Tensor SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}

noncomputable def localSchedule
    (ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))) (x : A)
    (i : Fin (m x)) : ℕ → Tick (AdjoinRoot (Q x)) (I x i) :=
  pieceSchedule (ps x) i

structure LocalTables (h : Atlas Γ U) (E : Ext Γ Q)
    (ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))) : Prop where
  length : Calc Γ (fun x => (ps x).length)
  source : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val))
      ⦃a : B → ℕ⦄, Calc Δ a → (∀ y, a y < (ps (f y)).length) →
      ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
      (h.atAxis t (j:=j) cj).Known
        (fun y => (localSchedule ps (f y) (j y) (a y)).src (i y))
  scalar : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val))
      ⦃a : B → ℕ⦄, Calc Δ a → (∀ y, a y < (ps (f y)).length) →
      ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
      Elt (E.scope t) (fun y => (localSchedule ps (f y) (j y) (a y)).scale (i y))
  pairing : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val))
      ⦃a : B → ℕ⦄, Calc Δ a → (∀ y, a y < (ps (f y)).length) →
      ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
      (h.atAxis t (j:=j) cj).Maybe
        (fun y => ((localSchedule ps (f y) (j y) (a y)).combine).get (i y))

namespace LocalTables
variable {h : Atlas Γ U} {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}
  (w : LocalTables h E ps)

include w in
theorem visible : h.Visible E (fun x => (ps x).length) (localSchedule ps) := by
  intro B Δ f t a ca ha i hi
  let u := (Request.into Γ m).trans t
  let j : ∀ y, Fin (m ((f y).1)) := fun y => (f y).2
  have cj : Calc Δ (fun y => (j y).val) := (Request.index h.count.wide).scope t
  have hi' : (h.atAxis u (j:=j) cj).Known i := hi
  exact ⟨w.source u cj ca ha hi',w.scalar u cj ca ha hi',w.pairing u cj ca ha hi'⟩

theorem run [∀ x i, DecidableEq (I x i)] (x : A) (i : Fin (m x)) :
    Sync.run (localSchedule ps x i) (ps x).length = (chain (ps x) i).mulVec :=
  pieceSchedule_run _ _

end LocalTables
end BSV2.RAM.Gen


