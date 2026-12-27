import BSV2.LunaMovesFeedLoad
import BSV2.LunaReachResident

/-! Enter a stored layer, retaining its input while constructing all frontier rows. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Recovery (block)
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {j : X → ℕ} {A : ∀ x, (u x).val.StripeRow} {rev : Bool} {i : ℕ}
  {F : Provider (p^(d+1))}

noncomputable section

theorem luna_enter_rows (L : SparseLayer Γ u F j)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => ((u y).val.cold 4+(u y).val.layerSize) +
        (points (u y) + rowFee F (u y) rev (j y))) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧ ResidentRows (u y) rev (j y) w ∧
      Groups (code (u y)) w (slotAt (u y) 0) (input (u y) rev (j y) (A y))) := by
  refine (luna_install_load (u:=u) t hi hj he hm hd).seq
    (S:=fun y => points (u y) + rowFee F (u y) rev (j y)) ?_
  intro Y Δ g v hw
  have build := (L.scope v).buildRows (flagsAt_frozen (u:=fun y => u (g y)) (t.trans v))
    (fun y => baseAt_le_slotAt (u (g y)) 8) (fun y => (hw y).1.paths)
    (fun y => (hw y).1.flags)
  refine build.post ?_
  intro y w hw'
  obtain ⟨n,hn⟩ := hw'.1
  have hflags : slotAt (u (g y)) 0 + extent (u (g y)) ≤ flagsAt (u (g y)) :=
    slotAt_before_flags _ (by decide : 0<8)
  have hins := (hw y).1.advance hn (baseAt_le_slotAt (u (g y)) 8)
  have hgroup := (hw y).2.retain (fun l _ hl => hn l (.inl (hl.trans_le hflags)))
  refine ⟨hins,⟨⟨hins.paths,hins.count⟩,?_⟩,hgroup⟩
  simpa only [sectionProgram_length] using hw'.2

end
end BSV2.RAM.Main.Job.WideJob
