import BSV2.LunaSpaceTransition

/-! Consequence and identity rules for buffer transitions. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
  {C C' C'' : ∀ i, Buffers (u i)} {R S : X → ℕ}

namespace Transition

theorem mono (h : Transition Γ u rev j C C' R) (he : ∀ i, R i ≤ S i) :
    Transition Γ u rev j C C' S := by
  intro Y Δ f v init
  exact (h v init).mono (fun i => he (f i))

theorem congr (h : Transition Γ u rev j C C' R) (he : ∀ i, C' i = C'' i) :
    Transition Γ u rev j C C'' R := by
  have e : C' = C'' := funext he
  subst C''
  exact h

theorem weaken (h : Transition Γ u rev j C C' R)
    (he : ∀ i k, k < 8 → ∀ D, C'' i k = some D → C' i k = some D) :
    Transition Γ u rev j C C'' R := by
  intro Y Δ f v init
  refine (h v init).post ?_
  intro i w hw
  exact ⟨hw.1,hw.2.1,fun k hk D hd => hw.2.2 k hk D (he (f i) k hk D hd)⟩

theorem skip : Transition Γ u rev j C C (fun _ => 0) := by
  intro Y Δ f v init
  exact Work.skip (fun i => ⟨⟨0,Keeps.refl _ _ _⟩,init i⟩)

end Transition
end
end BSV2.RAM.Main.Job.WideJob

