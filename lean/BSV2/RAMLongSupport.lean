import BSV2.RAMLongMasked

/-! Charge the support scans across levels. Retain the finer profile
for the kernels: the two kinds of work need not peak together. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open Filter

theorem layer_add {a : ℕ → ℕ} {T U : ℕ → ℕ → ℕ} {k l : ℕ}
    (ht : Budgeted a k (layerTime T)) (hu : Budgeted a l (layerTime U)) :
    Budgeted a (max k l) (layerTime (fun n j => T n j+U n j)) := by
  apply (ht.add hu).mono
  refine Eventually.of_forall fun n => ?_
  unfold layerTime
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => show T n j+U n j+1 ≤ T n j+1+(U n j+1) by omega

def Kernels (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ), Profiled p d a k T ∧
    MaskedLayers p d b a N T false 11 ∧ MaskedLayers p d b a N T false 12 ∧
    MaskedLayers p d b a N T true 11

theorem Kernels.program {a : ℕ → ℕ} (h : Kernels p d b a) (ha : ∀ᶠ n in atTop, 0<a n) :
    LongProgram p d b a := by
  obtain ⟨N,k,T,hT,h₁,h₂,h₃⟩ := h
  exact ⟨N,_,_,layer_add (mask_budget p ha) (hT.bound ha),
    h₁.toLayers (by decide),h₂.toLayers (by decide),h₃.toLayers (by decide)⟩

end

end BSV2.RAM.Main.Job
