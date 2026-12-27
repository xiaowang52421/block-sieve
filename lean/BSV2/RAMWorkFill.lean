import BSV2.RAMWorkLoop
import BSV2.RAMMark

/-! Build a full vector, preserving everything outside it. Both
the address and the word come from the uniform expression calculus. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

theorem Work.fill {n : X → ℕ} {F : ∀ x, Fin (n x) → ℕ → Prop}
    (ha : Frozen Γ a) (hn : Quick Γ n)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → ∀ hi : ∀ y, i y < n (f y),
      (∀ y, Keeps (a (f y)) (i y) (Γ.mem (f y)) (Δ.mem y)) →
      ∃ v, Quick Δ v ∧ ∀ y, F (f y) ⟨i y,hi y⟩ (v y)) :
    Work Γ n (fun x w => Keeps (a x) (n x) (Γ.mem x) w ∧
      ∀ j, F x j (w (a x+j.val))) := by
  let I x k w := Keeps (a x) k (Γ.mem x) w ∧
    ∀ j : Fin (n x), j.val < k → F x j (w (a x+j.val))
  have init x : I x 0 (Γ.mem x) := ⟨.refl _ _ _,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  refine (Work.scan hn init ?_).post fun _ _ hw => ⟨hw.1,fun j => hw.2 j j.isLt⟩
  intro Y Δ f p i ci hi H
  obtain ⟨v,hv,hf⟩ := h p ci hi (fun y => (H y).1)
  apply Work.store ((ha p).add ci.num) hv
  intro y
  refine ⟨(H y).1.write_next _,fun j hj => ?_⟩
  rw [write]
  split
  · next he =>
    have e : j = ⟨i y,hi y⟩ := Fin.ext (by change j.val=i y; omega)
    rw [e]; exact hf y
  · exact (H y).2 j (by omega)

theorem Work.array {n : X → ℕ} {F : X → ℕ → ℕ} (ha : Frozen Γ a) (hn : Quick Γ n)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < n (f y)) →
      (∀ y, Keeps (a (f y)) (i y) (Γ.mem (f y)) (Δ.mem y)) →
      Quick Δ (fun y => F (f y) (i y))) :
    Work Γ n (fun x w => Keeps (a x) (n x) (Γ.mem x) w ∧ ArrayAt w (a x) (n x) (F x)) := by
  refine (Work.fill (F:=fun x j z => z=F x j.val) ha hn ?_).post
    fun _ _ hw => ⟨hw.1,fun j hj => hw.2 ⟨j,hj⟩⟩
  exact fun _ _ _ p _ ci hi H => ⟨_,h p ci hi H,fun _ => rfl⟩

end BSV2.RAM
