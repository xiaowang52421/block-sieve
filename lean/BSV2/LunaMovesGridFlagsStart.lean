import BSV2.LunaMovesGridFeedBuffer
import BSV2.LunaReachGridBitmapInit

/-! Copy the input bitmap into the first frontier row. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}

theorem copy_initial_flags (t : Live (frame p d b) Γ (fun y => (u y).val))
    (h : ∀ y, Flags (Γ.mem y) 0 (((startSet (u y) rev (j y)).map (code (u y)).toEmbedding))) :
    Work Γ (fun y => points (u y)) (fun y w =>
      Keeps (flagsAt (u y)) (points (u y)) (Γ.mem y) w ∧
      FlagRows (u y) rev (j y) (flagsAt (u y)) 0 w) := by
  have below (z : WideJob p d b) : points z ≤ flagsAt z := by
    unfold flagsAt slotAt baseAt countAt tableAt
    rw [number]
    omega
  refine (Work.fill (F:=fun y i v =>
    v = if i ∈ ((startSet (u y) (rev) (j y)).map (code (u y)).toEmbedding)
      then 1 else 0) (flagsAt_frozen t) (point_count (u:=u) t).num ?_).post ?_
  · intro Y Δ f v i ci hi hk
    let k : ∀ y, Fin (points (u (f y))) := fun y => ⟨i y,hi y⟩
    have hv : ∀ y, Δ.mem y (i y) =
        if k y ∈ ((startSet (u (f y)) rev (j (f y))).map (code (u (f y))).toEmbedding)
        then 1 else 0 := by
      intro y
      have he := hk y (i y) (.inl ((hi y).trans_le (below (u (f y)))))
      have hh := h (f y) (k y)
      simp only [zero_add] at hh
      exact he.trans hh
    exact ⟨_,ci.num.read hv ((Bound.const 1).mono (fun _ => by split <;> decide)),
      fun _ => rfl⟩
  · intro y w hw
    refine ⟨hw.1,?_⟩
    intro k hk
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rw [flagRow_zero,frontier_zero]
    exact hw.2

end
end BSV2.RAM.GridRun.Job.WideJob

