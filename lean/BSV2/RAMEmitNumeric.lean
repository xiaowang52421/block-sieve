import BSV2.RAMEmitAdvance

/-! Run an actual normal step into a nonempty accumulator. This ordinary Work statement has no extra factor for matrix generation. -/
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

theorem addNormal (adj : Bool) (hi : Frozen Γ i)
    (h : ∀ y, i y < (sectionProgram (u y)).length) (E : EdgeSpace Γ u src dst loc D)
    (fb : Bitmap Γ u addr dst (fun y => extent (u y)) loc
      (fun y => frontier (u y) rev (j y) (i y)))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => allowanceAt F (u y) rev (j y) (i y))
      (fun y w => Updating (u y) (dst y) (loc y)
        (A₀ y + normalPlate adj (u y) (sectionStep (u y) (i y) (h y)).plan (betaJ (u y) (j y))
          (sectionStep (u y) (i y) (h y)).act (frontier (u y) rev (j y) (i y)) (D y)) (Γ.mem y) w) := by
  have valid y : i y < (ratePlans (u y)).length := by
    rw [ratePlans_length_program]
    exact h y
  exact visitsAt_work (u:=u) (j:=j) (i:=i) (rev:=rev) L.alpha L.sparse valid
    ((L.atIndex hi h).normal adj E fb old)

end SparseLayer

end WideJob
end

end BSV2.RAM.Main.Job
