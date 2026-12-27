import BSV2.GenRunLevel

/-! Charge generated code in the fast frame. All scratch writes are
confined to the charged interval even when the initial memory is arbitrary. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Frame A} {Δ : Frame B} {Θ : Frame C}
  {f : B → A} {g : C → B} {a n : A → ℕ}
  {P : A → Mem → Prop}

namespace Allowance
variable (L : Allowance Γ)

theorem execute (ha : Quick Γ a) (h : Build (L.openAt ha.wide) P) :
    ∃ k, Work Γ (fun x => L.base x^k) (fun x w =>
      Keeps (a x) (L.base x^k) (Γ.mem x) w ∧ P x w) := by
  obtain ⟨c,k,hc⟩ := h.uniform
  refine ⟨k,Work.call c (Ports.cons ha Ports.nil) (Γ.words.bound k) ?_⟩
  intro x
  exact hc x

theorem array (ha : Quick Γ a) {F : A → ℕ → ℕ}
    (h : Table (L.openAt ha.wide) n F) (cn : Calc (L.openAt ha.wide) n) :
    ∃ k, Work Γ (fun x => (n x+1)*L.base x^k) (fun x w =>
      Keeps (a x) ((n x+1)*L.base x^k) (Γ.mem x) w ∧ ArrayAt w (a x) (n x) (F x)) := by
  obtain ⟨c,k,hc⟩ := h.longRun cn
  refine ⟨k,Work.call c (Ports.cons ha Ports.nil) (Γ.words.bound k) ?_⟩
  intro x
  exact hc x

end Allowance

end BSV2.RAM.Gen
