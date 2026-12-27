import BSV2.GenGroupTensor
import BSV2.GenGroupCount

/-! Common data for all groups. Each prime can be queried by
ordinal under any extension of the current register frame. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle
variable {m l : A → ℕ}

structure Kit (E : Ext Γ Q) (m N l n : A → ℕ)
    (M : ∀ x, Moduli (Fin (m x)) (N x))
    (Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)) : Prop where
  count : Calc Γ m
  small : Short Γ.toFrame m
  deep : ∀ x, 3≤m x
  bound : ∀ x i, (M x).q i≤l x
  limit : Short Γ.toFrame l
  clock : Calc Γ n
  nonzero : ∀ x, 0<n x
  issue : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, Fin (m (f y))⦄, Calc Δ (fun y => (i y).val) →
      let q := fun y => (M (f y)).q (i y)
      ∃ (cq : Calc Δ q) (sq : Short Δ.toFrame q),
        Room (Book.fin cq sq) (E.scope t) (fun y => n (f y)) (fun y => 16*q y)
          (fun y => ((M (f y)).axisPhase (Z (f y)) (i y)).forwardMatrix.mulVec)

namespace Kit
variable {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}

theorem scope (h : Kit E m N l n M Z) (t : Link Γ Δ f) :
    Kit (E.scope t) (fun y => m (f y)) (fun y => N (f y)) (fun y => l (f y))
      (fun y => n (f y)) (fun y => M (f y)) (fun y => Z (f y)) :=
  ⟨h.count.scope t,t.short h.small,fun _ => h.deep _,fun _ => h.bound _,t.short h.limit,
    h.clock.scope t,fun _ => h.nonzero _,fun _ _ _ u i ci => h.issue (t.trans u) (i:=i) ci⟩

abbrev part (h : Kit E m N l n M Z) (x : A) := groupBy (h.deep x)

end Kit
end Bundle

end BSV2.RAM.Gen
