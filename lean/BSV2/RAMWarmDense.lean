import BSV2.RAMWarmFeed

/-! Execute a complete long Fourier layer on the word machine. This is a
dense visit count, including cold preparation, loads and stores. -/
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
variable [Fact (1<p^(d+1))]

def fullCost (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) :=
  (z.val.cold h+z.val.layerSize)+(price F h z+z.val.layerSize)

theorem dense (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hq : ∀ y, Capacity F c h (u y))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => fullCost F h (u y)) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y))) := by
  refine (feed (u:=u) (A:=A) t hi hj he hq hm hd).seq
    (S:=fun y => price F h (u y)+(u y).val.layerSize) ?_
  intro Y Δ g v hw
  let f y := u (g y)
  refine (execute_whole (u:=f) (rev:=rev) (j:=fun y => j (g y)) (A:=fun y => A (g y))
    (t.trans v) (fun y => hq (g y)) (fun y => (hw y).1.count)
    (fun y => (hw y).2.1) (fun y => (hw y).2.2)).seq (S:=fun y => (f y).val.layerSize) ?_
  intro Z Θ l r hv
  let e y := f (l y)
  have run := (t.trans v).trans r
  have H y := (hw (l y)).1.advance (hv y).1 le_rfl
  have q := store_back (u:=e) (A:=fun y => A (g (l y))) run hi ((hj.scope v).scope r)
    (fun y => he (g (l y))) (tables.scope run) (array_fast (u:=e) c run)
    (fun y => usable c (e y)) (fun y => (H y).paths) (fun y => (H y).flags)
    (fun y => (hv y).2)
  exact q.post fun y _ h => ⟨(H y).commit h.1 hi,h.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
