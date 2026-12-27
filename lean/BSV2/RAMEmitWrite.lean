import BSV2.RAMEmitNumeric

/-! Produce a fresh normal plate. Initialization is charged once per packed word, independently of the preparatory limit. -/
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
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {j i : X → ℕ} {rev : Bool} {addr : X → ℕ}
variable [Fact (1<p^(d+1))]
namespace SparseLayer
variable (L : SparseLayer Γ u F j)
include L

theorem writeNormal (adj : Bool) (hi : Frozen Γ i)
    (h : ∀ y, i y < (sectionProgram (u y)).length) (E : EdgeSpace Γ u src dst loc D)
    (fb : Bitmap Γ u addr dst (fun y => extent (u y)) loc
      (fun y => frontier (u y) rev (j y) (i y))) :
    Work Γ (fun y => extent (u y) + allowanceAt F (u y) rev (j y) (i y))
      (fun y w => Updating (u y) (dst y) (loc y)
        (normalPlate adj (u y) (sectionStep (u y) (i y) (h y)).plan (betaJ (u y) (j y))
          (sectionStep (u y) (i y) (h y)).act (frontier (u y) rev (j y) (i y)) (D y)) (Γ.mem y) w) := by
  refine (zero_plate (u:=u) E.live E.write).seq
    (S:=fun y => allowanceAt F (u y) rev (j y) (i y)) ?_
  intro Y Δ f t H
  have hc y : Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y) :=
    ⟨_,⟨0,Keeps.refl _ _ _⟩,(H y).1⟩
  have step := (L.scope t).addNormal (i:=fun y => i (f y)) (A₀:=fun _ => 0)
    adj (hi.scope t) (fun y => h (f y)) (E.scope t hc) (fb.scope t hc) (fun y => (H y).2)
  refine step.post ?_
  intro y w hw
  rw [zero_add] at hw
  exact ⟨(hc y).trans hw.1,hw.2⟩

end SparseLayer

end WideJob
end

end BSV2.RAM.Main.Job
