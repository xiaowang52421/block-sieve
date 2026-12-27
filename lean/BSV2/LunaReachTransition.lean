import BSV2.RAMBuffersBasic
import BSV2.RAMEdgeUpdate

/-! A single slot write preserves every other initialized slot and the resident rows. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {z : WideJob p d b} {rev : Bool} {j k : ℕ} {m w : Mem}
variable {C : Buffers z} {D : Plate z}

theorem Stores.write (h : Stores z rev j C m) (hk : k < 8)
    (step : Updating z (slotAt z k) (tempAt z) D m w) :
    Above (baseAt z) m w ∧ Stores z rev j (putAt C k D) w := by
  have hs := slotAt_before_flags z hk
  have ht : slotAt z k ≤ tempAt z := (Nat.le_add_right ..).trans (hs.trans (flagsAt_le_tempAt z))
  obtain ⟨n,hn⟩ := step.1.stay ht
  refine ⟨Above.of_keeps hn (baseAt_le_slotAt z k),h.1.advance hk step.1,?_⟩
  intro i hi D' hD'
  by_cases he : i = k
  · subst i
    simp only [putAt,↓reduceIte,Option.some.injEq] at hD'
    subst D'
    exact step.2
  · have old : C i = some D' := by simpa only [putAt,he,↓reduceIte] using hD'
    exact step.1.preserve (h.2 i hi D' old)
      ((slotAt_before_flags z hi).trans (flagsAt_le_tempAt z)) (slotAt_separate z he)

theorem Transition.put {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
    {rev : Bool} {j R : X → ℕ} {C : ∀ i, Buffers (u i)} {D : ∀ i, Plate (u i)}
    {k : ℕ} (hk : k < 8)
    (run : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ i, Stores (u (f i)) rev (j (f i)) (C (f i)) (Δ.mem i)) →
      Work Δ (fun i => R (f i)) (fun i w =>
        Updating (u (f i)) (slotAt (u (f i)) k) (tempAt (u (f i))) (D (f i)) (Δ.mem i) w)) :
    Transition Γ u rev j C (fun i => putAt (C i) k (D i)) R := by
  intro Y Δ f t h
  exact (run t h).post fun i _ hw => (h i).write hk hw

end
end BSV2.RAM.Main.Job.WideJob
