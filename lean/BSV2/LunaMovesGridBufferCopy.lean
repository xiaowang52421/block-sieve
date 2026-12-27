import BSV2.LunaMovesGridBufferAdd

/-! Copy a plate by zeroing the destination and adding the source. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
variable {C : ∀ i, Buffers (u i)} {a k : ℕ}

theorem Transition.copy (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : a < 8) (hk : k < 8) (ne : a ≠ k) {D : ∀ i, Plate (u i)}
    (hd : ∀ i, C i a = some (D i)) :
    Transition Γ u rev j C (fun i => putAt (C i) k (D i)) (fun i => extent (u i)) := by
  have z : Transition Γ u rev j C (fun i => putAt (C i) k 0) (fun i => extent (u i)) :=
    Transition.zero t hk
  have d' : ∀ i, putAt (C i) k 0 a = some (D i) := fun i => by simp [putAt, ne, hd i]
  have a' : ∀ i, putAt (C i) k 0 k = some (0 : Plate (u i)) := fun i => by simp [putAt]
  have s : Transition Γ u rev j (fun i => putAt (C i) k 0)
      (fun i => putAt (putAt (C i) k 0) k (0 + D i)) (fun i => extent (u i)) :=
    Transition.add t ha hk ne d' a'
  have e : (fun i => putAt (putAt (C i) k 0) k (0 + D i)) =
      (fun i => putAt (C i) k (D i)) := by
    funext i l
    by_cases hl : l = k <;> simp [putAt, hl]
  simpa only [e] using z.chain s

end
end BSV2.RAM.GridRun.Job.WideJob
