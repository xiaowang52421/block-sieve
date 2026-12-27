import BSV2.LunaSectionGridPlateExternal
import BSV2.GridRunPassMove

/-! Complete a generated scale pass on ordinary physical plates. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc src dst : X → ℕ} {c : ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}
variable {D A₀ : ∀ y, Plate (u y)}

theorem plate_run (F : Kernel (p^(d+1))) (adj : Bool)
    (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (ha : Frozen Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y))
    (bs : ∀ y, s y≤H (u y).val.n)
    (room : ∀ y, FitsPass c (u y) (q y) (s y) (loc y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (hc : ∀ y, Capacity F c h (u y))
    (hf : ∀ y, FitsTray (u y) (q y) (s y))
    (hx : Frozen Γ src) (hd : Frozen Γ dst)
    (hi : ∀ y, src y + extent (u y) ≤ loc y)
    (ho : ∀ y, dst y + extent (u y) ≤ loc y)
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + portion (u y) (q y) adj (targets (u y) (q y) (s y) (l y)) (D y))) := by
  refine use_within (A:=3) (with_pass (e:=spec) (R:=fun y => passFee F h (u y) (q y))
    h t E ha hl hs bs room prior ?_) ?_
  · intro Y Δ f r K H
    refine (K.accumulate (D:=fun y => D (f y)) (A₀:=fun y => A₀ (f y))
      F h adj (fun _ => hc _) (fun _ => hf _) (hx.scope r) (hd.scope r)
      (fun _ => hi _) (fun _ => ho _) (fun y => hold (input _) (H y) (hi _))
      (fun y => hold (old _) (H y) (ho _))).post ?_
    intro y w hw
    obtain ⟨⟨m,h₀,h₁⟩,h₂⟩ := hw
    exact ⟨⟨m,(H y).trans h₀,h₁⟩,h₂⟩
  intro y
  have hn := (SparseCount.need_pos ..).trans_le (spec y).count
  have hh : (u y).val.cold h ≤ passFee F h (u y) (q y) :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hn)).trans (Nat.le_add_right ..)
  omega

end
end BSV2.RAM.GridRun.Job.WideJob