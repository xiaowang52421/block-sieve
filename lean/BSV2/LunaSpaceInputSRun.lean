import BSV2.LunaSpaceInputSProgram
import BSV2.LunaMovesInputSStages

/-! Compose the input-resolution layer loops in both directions. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {N : ℕ} {T : ℕ → ℕ → ℕ → ℕ}

theorem forward_layers (h : Layers p d b N T false 11)
    (q : Layers p d b N T false 12) : Forwards p d b N (layerTime T) := by
  intro X Γ f t ha hv
  have k z : Region (f z).n 11 (f z).m (Γ.mem z) := ⟨_,(hv z).keeps⟩
  have h₁ := h.loop (by decide) (by decide) t ha (fun z => (k z).lower (by decide))
    (A:=fun z => (f z).scattered (f z).F) (fun z => (hv z).first)
  apply Work.chain h₁
  intro Y Δ g l H
  have h₂ y := (k (g y)).trans (H y).1.region
  have h₃ y := (H y).1.right (hv _).second
  apply (q.loop (by decide) (by decide) (t.trans l) (fun y => ha (g y))
    (fun y => (h₂ y).lower (by decide)) (A:=fun y => (f (g y)).scattered (f (g y)).G) h₃).post
  intro y w hw
  let x := f (g y)
  refine ⟨_,_,x.forward_spec x.F,x.forward_spec x.G,
    (h₂ y).next hw.1.region (by decide),?_,hw.2⟩
  obtain ⟨_,hk⟩ := hw.1.region
  exact (H y).2.left hk (x.row_room (by decide : 11<12))

theorem backward_layers (h : Layers p d b N T true 11) :
    Backwards p d b N (layerTime T) := by
  intro X Γ f t ha Y hv
  apply (h.loop (by decide) (by decide) t ha (fun z => (hv z).stable)
    (A:=fun z => (f z).asRows (Y z)) (fun z => (hv z).stored)).post
  intro z w hw
  exact ⟨_,(f z).backward_spec (Y z),(hv z).stable.next hw.1.region (by decide),hw.2⟩

theorem LongProgram.stages {α : ℝ} (h : LongProgram p d b α) : Stages p d b α := by
  obtain ⟨N,k,T,hT,h₁,h₂,h₃⟩ := h
  exact ⟨N,k,_,hT,forward_layers h₁ h₂,backward_layers h₃⟩

end
end BSV2.RAM.AtResolution
