import BSV2.LunaMovesGridFlagsStart

/-! Install the tables and copy the input mask without disturbing slot zero. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
variable {D : ∀ y, Plate (u y)}

theorem Installed.groups {z : WideJob p d b} {r : Bool} {l : ℕ} {m w : Mem} {A : Plate z}
    (h : Installed z r l m w) (hd : Groups (code z) m (slotAt z 0) A) :
    Groups (code z) w (slotAt z 0) A := by
  have he : tableAt z + ((points z + points z) + 1) ≤ slotAt z 0 := by
    rw [slotAt_zero]
    unfold baseAt countAt
    rw [number]
    omega
  exact hd.retain fun a ha _ => h.work a (.inr (he.trans ha))

theorem install_flags (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hm : ∀ y, (u y).val.Mask rev (j y) 0 (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (slotAt (u y) 0) (D y)) :
    Work Γ (fun y => (u y).val.cold 4 + points (u y)) (fun y w =>
      Prior (u y) w ∧ FlagRows (u y) rev (j y) (flagsAt (u y)) 0 w ∧
      Groups (code (u y)) w (slotAt (u y) 0) (D y)) := by
  refine ((install (u:=u) (j:=j) 4 t hm).seq (S:=fun y => points (u y)) ?_)
  intro Y Δ f v H
  refine (copy_initial_flags (t.trans v) (fun y => (H y).flags_start)).post ?_
  intro y w hw
  have pr : Prior (u (f y)) (Δ.mem y) := ⟨(H y).paths,(H y).count⟩
  have ha : Above (baseAt (u (f y))) (Δ.mem y) w :=
    .of_keeps hw.1 (baseAt_le_slotAt (u (f y)) 8)
  have hg := (H y).groups (hd (f y))
  refine ⟨pr.advance ha le_rfl,hw.2,hg.retain ?_⟩
  intro a h₁ h₂
  exact hw.1 a (.inl (h₂.trans_le (slotAt_before_flags (u (f y)) (by decide : 0 < 8))))

end
end BSV2.RAM.GridRun.Job.WideJob


