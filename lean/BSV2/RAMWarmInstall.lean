import BSV2.RAMWarmResident
import BSV2.RAMWarmFees
import BSV2.RAMWarmHeader

/-! Start with the actual bitmap. Build both reorderings, generate the axis
count and emit all fields for the complete program. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}

variable {rev : Bool}

theorem install (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w => Installed (u y) rev (j y) (Γ.mem y) w) := by
  refine (table_run (u:=u) h t).chain ?_
  intro Y Δ g v hw
  obtain ⟨k,q⟩ := count_run (u:=fun y => u (g y)) (t.trans v)
  refine (scalar _ h k q).post ?_
  intro y w hv
  obtain ⟨⟨len,hk⟩,ht⟩ := hw y
  have ha := above (u (g y))
  have he : block (u (g y)).val.n 13 ≤ tableAt (u (g y)) := Nat.le_add_right ..
  exact ⟨(Region.of_keeps hk he).trans (Region.of_keeps hv.1 (he.trans ha)),
    ((hm _).left hk le_rfl).left hv.1 ha,directions_left ht hv.1 le_rfl,hv.2⟩

theorem board_run [Fact (1<p^(d+1))] (h c : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧ Header c (u y) w) := by
  refine (install (u:=u) (j:=j) h t hm).chain ?_
  intro Y Δ g v hw
  obtain ⟨k,q⟩ := issue (u:=fun y => u (g y)) c (t.trans v)
  exact (scalar _ h k q).post fun y _ hv =>
    ⟨(hw y).advance hv.1 (split c _).1,hv.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
