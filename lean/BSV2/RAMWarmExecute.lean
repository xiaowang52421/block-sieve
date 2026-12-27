import BSV2.RAMWarmHeader
import BSV2.LocalBudget

/-! Call the complete generated program from a live frame and recover the
correct matrix output with its exact protected memory interval. -/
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

variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}

def price (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) :=
  Slice.wholeBudget F z.val.n z.val.S (rankAt z) (points z) 4 h z.val.packs (axes z)

variable [Fact (1<p^(d+1))]

theorem compute {z : WideJob p d b} {m : Mem} {j : ℕ} {D : z.val.StripeRow}
    (hq : Capacity F c h z) (hb : Header c z m)
    (hd : Groups (code z) m (arrayPos c z) (input z rev j D)) :
    Slice.WholeRun F (Supply.base p) c (Slice.degree F c) (call z rev) m (price F h z)
      (fun w => Keeps (baseAt z) ((z.val.n+2)^(c+5)) m w ∧
        Groups (code z) w (arrayPos c z) (output z rev j D)) := by
  let : NeZero z.val.lanes := ⟨(shape.pos z.val).ne'⟩
  rw [← global_eq]
  exact Slice.run_whole (L:=z.val.lanes) (M:=(engine p d b).factors z) rev hq.ready
    (le_max_right ..) hq.base hq.packs le_rfl (radix_choice p) (radix_unit d hp.out)
    hb ((engine p d b).entire z) _ hd

theorem execute_whole (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hq : ∀ y, Capacity F c h (u y))
    (hg : ∀ y, Γ.mem y (countAt (u y)) = axes (u y))
    (hb : ∀ y, Header c (u y) (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (arrayPos c (u y))
      (input (u y) rev (j y) (A y))) :
    Work Γ (fun y => price F h (u y)) (fun y w =>
      Keeps (baseAt (u y)) (((u y).val.n+2)^(c+5)) (Γ.mem y) w ∧
      Groups (code (u y)) w (arrayPos c (u y)) (output (u y) rev (j y) (A y))) :=
  Work.whole (available (u:=u) rev t hg)
    (fun y => compute (rev:=rev) (j:=j y) (D:=A y) (hq y) (hb y) (hd y))

end WideJob
end

end BSV2.RAM.Main.Job
