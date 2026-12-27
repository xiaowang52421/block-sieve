import BSV2.LunaSectionVDenseSpec
import BSV2.LunaReachVDensePoint

/-! Write a short field for every mixed-radix address in a selected atlas. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit SparseCount
variable {A : Type} {Γ : Scope A} {m M t R : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x j, Fintype (I x j)]
  {U : ∀ x, Radix.Letters (I x)}

theorem Atlas.fillAddresses (h : Atlas Γ U)
    (hn : Quick Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (ht : Read Γ t) (hm : Read Γ M) (hle : ∀ x, Γ.free x ≤ t x)
    (hr : ∀ x, 1 ≤ R x)
    (hc : Budget Γ.toFrame R (fun x => Fintype.card (Address (I x))))
    (P : ∀ x, Address (I x) → ℕ → Mem → Prop)
    (payload : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ q : Link Γ Δ f,
      ∀ Y : ∀ y, Address (I (f y)), (h.scope q).Point Y →
        Strip Δ (fun y => M (f y)) (fun y a w => P (f y) (Y y) a w)) :
    Task Γ.toFrame R (fun x w =>
      (∀ j < Γ.free x, w j = Γ.mem x j) ∧
      ∀ y : Address (I x), P x y (t x+(Radix.code (U x) y).val*M x) w) := by
  let V := fun x => Fintype.card (Address (I x))
  let S := fun x i a w => ∀ hi : i < V x,
    P x ((Radix.code (U x)).symm ⟨i,hi⟩) a w
  have out : Task Γ.toFrame R (fun x w =>
      (∀ j < Γ.free x, w j = Γ.mem x j) ∧ ∀ i < V x, S x i (t x+i*M x) w) := by
    apply Task.fillRowsSpec (P:=S) hn ht hm hle hr hc
    intro B Δ f q i ci hi
    let Y := fun y => (Radix.code (U (f y))).symm ⟨i y,hi y⟩
    have cy : (h.scope q).Point Y :=
      (h.scope q).pointDecode (fun y => ⟨i y,hi y⟩) ci (q.wide hn.wide)
    apply (payload q Y cy).implies
    intro y a w hw _
    exact hw
  apply out.weaken
  intro x w hw
  refine ⟨hw.1,fun y => ?_⟩
  have hv := hw.2 (Radix.code (U x) y).val (Radix.code (U x) y).isLt
    (Radix.code (U x) y).isLt
  have he : (⟨(Radix.code (U x) y).val, (Radix.code (U x) y).isLt⟩ :
      Fin (V x)) = Radix.code (U x) y := rfl
  simpa only [S, V, he, Equiv.symm_apply_apply] using hv

end BSV2.RAM.Gen