import BSV2.LunaMovesGridBufferZero

/-! Add two initialized plates, preserving the first slot. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
variable {C : ∀ i, Buffers (u i)} {a k : ℕ}

theorem Transition.add (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : a < 8) (hk : k < 8) (ne : a ≠ k) {D A : ∀ i, Plate (u i)}
    (hd : ∀ i, C i a = some (D i)) (hA : ∀ i, C i k = some (A i)) :
    Transition Γ u rev j C (fun i => putAt (C i) k (A i + D i)) (fun i => extent (u i)) := by
  refine Transition.put hk ?_
  intro Y Δ f v hs
  have src : ∀ i, Groups (code (u (f i))) (Δ.mem i) (slotAt (u (f i)) a) (D (f i)) :=
    fun i => (hs i).2 a ha _ (hd (f i))
  have dst : ∀ i, Groups (code (u (f i))) (Δ.mem i) (slotAt (u (f i)) k) (A (f i)) :=
    fun i => (hs i).2 k hk _ (hA (f i))
  refine (add_plate (u:=fun i => u (f i)) (D:=fun i => D (f i)) (A₀:=fun i => A (f i))
    (t.trans v) ((slotAt_frozen (u:=u) t a).scope v) ((slotAt_frozen (u:=u) t k).scope v)
    src dst (fun i => slotAt_separate (u (f i)) ne)).post ?_
  intro i w hw
  exact ⟨⟨_,⟨0,Keeps.refl _ _ _⟩,hw.1⟩,hw.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob
