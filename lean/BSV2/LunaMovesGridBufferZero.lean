import BSV2.GridRunTransition
import BSV2.LunaSectionGridPlateBuffer

/-! A zero plate is written without disturbing the resident rows or other buffers. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
variable {C : ∀ i, Buffers (u i)} {k : ℕ}

theorem Transition.zero (t : Live (frame p d b) Γ (fun y => (u y).val)) (hk : k < 8) :
    Transition Γ u rev j C (fun y => putAt (C y) k 0) (fun y => extent (u y)) := by
  refine Transition.put hk ?_
  intro Y Δ f v _
  refine (zero_plate (u:=fun y => u (f y)) (t.trans v)
    ((slotAt_frozen (u:=u) t k).scope v)).post ?_
  intro y w hw
  exact ⟨⟨_,⟨0,Keeps.refl _ _ _⟩,hw.1⟩,hw.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob
