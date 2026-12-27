import BSV2.RAMLongLoop
import BSV2.RAMCRTReduction

/-! Three actual layer loops suffice for the two input vectors and
the final adjoint. The second input reuses the first loop's scratch. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {a : ℕ → ℕ} {N : ℕ} {T : ℕ → ℕ → ℕ}

theorem forward_layers (h : Layers p d b a N T false 11)
    (q : Layers p d b a N T false 12) : Forwards p d b a N (layerTime T) := by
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

theorem backward_layers (h : Layers p d b a N T true 11) :
    Backwards p d b a N (layerTime T) := by
  intro X Γ f t ha Y hv
  apply (h.loop (by decide) (by decide) t ha (fun z => (hv z).stable)
    (A:=fun z => (f z).asRows (Y z)) (fun z => (hv z).stored)).post
  intro z w hw
  exact ⟨_,(f z).backward_spec (Y z),(hv z).stable.next hw.1.region (by decide),hw.2⟩

def LongProgram (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ), Budgeted a k (layerTime T) ∧
    Layers p d b a N T false 11 ∧ Layers p d b a N T false 12 ∧ Layers p d b a N T true 11

theorem LongProgram.stages (h : LongProgram p d b a) : Stages p d b a := by
  obtain ⟨N,k,T,hT,h₁,h₂,h₃⟩ := h
  exact ⟨N,k,_,hT,forward_layers h₁ h₂,backward_layers h₃⟩

end

end BSV2.RAM.Main.Job
