import BSV2.RAMWarmInstall
import BSV2.RAMWarmLoad
import BSV2.LunaSpaceSlots

/-! Install the resident tables and load the layer at the first slot. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Recovery (block)
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {j : X → ℕ} {A : ∀ x, (u x).val.StripeRow} {rev : Bool} {i : ℕ}

noncomputable section

theorem luna_table_input_safe (z : WideJob p d b) : safe z (tableAt z) (baseAt z) := by
  refine ⟨le_rfl,?_⟩
  rw [number]
  unfold baseAt countAt
  omega

theorem luna_install_load (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => (u y).val.cold 4+(u y).val.layerSize) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧
      Groups (code (u y)) w (slotAt (u y) 0) (input (u y) rev (j y) (A y))) := by
  refine (install (u:=u) (j:=j) 4 t hm).seq (S:=fun y => (u y).val.layerSize) ?_
  intro Y Δ g v hw
  let f y := u (g y)
  have load' := load (u:=f) (A:=fun y => A (g y)) (r:=fun y => tableAt (f y))
    (a:=fun y => baseAt (f y)) (t.trans v) hi (hj.scope v)
    (fun y => he (g y)) (tables.scope (t.trans v)) (origin.scope (t.trans v))
    (fun y => luna_table_input_safe (f y)) (fun y => (hw y).paths)
    (fun y => (hw y).flags) (fun y => (hd (g y)).scratch hi (he (g y)) (hw y).work)
  refine load'.post ?_
  intro y w hv
  exact ⟨(hw y).advance hv.1 le_rfl,by simpa only [slotAt,zero_mul,add_zero] using hv.2⟩

end
end BSV2.RAM.Main.Job.WideJob

