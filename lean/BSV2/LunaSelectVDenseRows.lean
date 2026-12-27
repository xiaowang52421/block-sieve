import BSV2.GenGridRecords
import BSV2.AppendixGridRadices

/-! Write a real directory and the corresponding matching rows for one clock tick. -/
namespace BSV2.RAM.Gen.Atlas

open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A : Type} {Γ : Scope A} {m n r F : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U}

theorem Visible.rows (v : h.Visible E n P) (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x j, Fintype.card (I x j) ≤ F x)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x) :
    Strip Γ (fun x => m x + m x*F x) (fun x a w =>
      Grid.Clock.Rows (U x) (fun j => (P x j (r x)).combine) w
        a (a+m x) (F x) (a+(m x+m x*F x))) := by
  have hs := h.directory.append ((v.pairing cr hr).strip cf sf hf)
  apply hs.implies
  intro x a w hw
  refine ⟨⟨by omega,hf x,hw.1⟩,by omega,?_⟩
  exact hw.2

end BSV2.RAM.Gen.Atlas
