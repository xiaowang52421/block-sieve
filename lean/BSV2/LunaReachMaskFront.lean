import BSV2.LunaReachTransition
import BSV2.LunaReachResidentBitmap
import BSV2.LunaSpaceMask

/-! Mask an initialized plate with a resident frontier, writing a separate slot. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {rev : Bool} {j i : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)} {a k : ℕ}

theorem Stage.maskFront (L : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y ≤ 2 * clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate false (frontier (u y) rev (j y) (i y)) (D y)))
      (fun y => extent (u y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have v := L.layer.live.trans t
  have B := ResidentRows.bitmap (fun y => (H y).1) v (hi.scope t) (fun y => he (f y)) hk
  have G y : Groups (code (u (f y))) (Δ.mem y) (slotAt (u (f y)) a) (D (f y)) :=
    (H y).2 a ha _ (hd (f y))
  have h := mask_plate false v (slotAt_frozen v a) (slotAt_frozen v k) B.base
    (fun y => frontier (u (f y)) rev (j (f y)) (i (f y))) (fun y => D (f y)) G B.stored
    (fun y => slotAt_separate (u (f y)) ne) B.sep
  exact h.post fun y _ hw => ⟨⟨Δ.mem y,⟨0,Keeps.refl _ _ _⟩,hw.1⟩,hw.2⟩

end
end BSV2.RAM.Main.Job.WideJob

