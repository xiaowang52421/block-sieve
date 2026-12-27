import BSV2.RAMBuffersBasic
import BSV2.RAMWorkBranch

/-! A buffer transition may branch on a frozen test. Each branch keeps the
initial memory below the buffer base. -/
namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit BSV2.RAM
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j R : X → ℕ} {C C' : ∀ x, Buffers (u x)}

theorem Transition.branch {P : X → Prop}
    (test : Frozen Γ (fun x => Appendix.Gen.bit (P x)))
    (yes : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y)) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y)))
    (no : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, ¬ P (f y)) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y))) :
    Transition Γ u rev j C C' R := by
  intro Y Δ f v h₀
  refine Work.branch (A:=fun y => P (f y)) (test v) ?_ ?_
  · intro Z Θ g t hp
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (C (f (g z))) (Θ.mem z) :=
      fun z => by rw [t.memory z]; exact h₀ (g z)
    refine (((yes (v.trans t.live) hp) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨by rw [← t.memory z]; exact hw.1, hw.2⟩
  · intro Z Θ g t hp
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (C (f (g z))) (Θ.mem z) :=
      fun z => by rw [t.memory z]; exact h₀ (g z)
    refine (((no (v.trans t.live) hp) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨by rw [← t.memory z]; exact hw.1, hw.2⟩

end
end BSV2.RAM.Main.Job.WideJob

