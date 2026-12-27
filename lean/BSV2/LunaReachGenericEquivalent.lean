import BSV2.LunaReachGenericVisible
import BSV2.LunaReachGenericAction

/-! The row-table interface characterizes visibility of the actual list
schedule. In particular the interface can be supplied by an existing
visible generator. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync Tensor SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {h : Atlas Γ U} {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}

theorem LocalTables.ofVisible (len : Calc Γ (fun x => (ps x).length))
    (v : h.Visible E (fun x => (ps x).length) (localSchedule ps)) :
    LocalTables h E ps := by
  refine ⟨len,?_,?_,?_⟩
  · intro B Δ f t j cj a ca ha i hi
    exact ((v.atGroup t (j:=j) cj) (.refl _) ca ha hi).source
  · intro B Δ f t j cj a ca ha i hi
    exact ((v.atGroup t (j:=j) cj) (.refl _) ca ha hi).scale
  · intro B Δ f t j cj a ca ha i hi
    exact ((v.atGroup t (j:=j) cj) (.refl _) ca ha hi).link

end BSV2.RAM.Gen
