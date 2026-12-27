import BSV2.RAMBuffersBasic
import BSV2.LunaSectionWalkDown

/-! Looping buffer transitions preserves the memory below the initial base. -/
namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit BSV2.RAM
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j a : X → ℕ} {I : ∀ x, ℕ → Buffers (u x)} {U : X → ℕ → ℕ}

theorem Transition.walk (ha : Frozen Γ a)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y)) (fun y => I (f y) (i y+1)) (fun y => U (f y) (i y))) :
    Transition Γ u rev j (fun x => I x 0) (fun x => I x (a x))
      (fun x => ∑ i ∈ Finset.range (a x), (U x i+1)) := by
  intro Y Δ f v h₀
  let J : Y → ℕ → Mem → Prop := fun y i m =>
    Above (baseAt (u (f y))) (Δ.mem y) m ∧
      Stores (u (f y)) rev (j (f y)) (I (f y) i) m
  have hz : ∀ y, J y 0 (Δ.mem y) :=
    fun y => ⟨⟨0, Keeps.refl _ _ _⟩, h₀ y⟩
  have hs : Work.Step Δ (fun y => a (f y)) J (fun y i => U (f y) i) := by
    intro Z Θ g t i hi hil hJ
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (I (f (g z)) (i z))
        (Θ.mem z) := fun z => (hJ z).2
    refine (((h (v.trans t) hi hil) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨Above.trans (hJ z).1 hw.1, hw.2⟩
  exact Work.walk (ha v) hz hs

theorem Transition.walkDown (ha : Frozen Γ a)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y+1)) (fun y => I (f y) (i y)) (fun y => U (f y) (i y))) :
    Transition Γ u rev j (fun x => I x (a x)) (fun x => I x 0)
      (fun x => ∑ i ∈ Finset.range (a x), (U x i+1)) := by
  intro Y Δ f v h₀
  let J : Y → ℕ → Mem → Prop := fun y i m =>
    Above (baseAt (u (f y))) (Δ.mem y) m ∧
      Stores (u (f y)) rev (j (f y)) (I (f y) i) m
  have hz : ∀ y, J y (a (f y)) (Δ.mem y) :=
    fun y => ⟨⟨0, Keeps.refl _ _ _⟩, h₀ y⟩
  have hs : Work.StepDown Δ (fun y => a (f y)) J (fun y i => U (f y) i) := by
    intro Z Θ g t i hi hil hJ
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (I (f (g z)) (i z+1))
        (Θ.mem z) := fun z => (hJ z).2
    refine (((h (v.trans t) hi hil) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨Above.trans (hJ z).1 hw.1, hw.2⟩
  exact Work.walkDown (ha.scope v) hz hs

end
end BSV2.RAM.Main.Job.WideJob

