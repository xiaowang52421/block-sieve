import BSV2.RAMBuffersStage
import BSV2.LunaReachTransition
import BSV2.LunaSelectClip

/-! An interval projection adds its contribution to one selected output buffer. The frontier rows and all other initialized buffers survive. -/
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

variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}
variable {lo hi ref : X → ℕ}
variable [Fact (1<p^(d+1))]

def cutAt (z : WideJob p d b) (j lo hi r : ℕ) (ht : r < clockAt z)
    (tr adj : Bool) (D : Plate z) : Plate z :=
  clip z (projectRequest z (tempAt z) lo hi r tr) adj
    (SparseCount.abnormal (oddStep z r ht).plan (betaJ z j)) D

theorem Stage.addClip (W : Stage Γ u F c j)
    (tr adj : Bool) (ha : a < 8) (hk : k < 8) (ne : a ≠ k)
    (hl : Frozen Γ lo) (hh : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) (hd : ∀ y, C y a = some (D y))
    (hA : ∀ y, C y k = some (A₀ y)) :
    Transition Γ u rev j C (fun y => putAt (C y) k
      (A₀ y + cutAt (u y) (j y) (lo y) (hi y) (ref y) (ht y) tr adj (D y)))
      (fun y => bothFee F 4 (u y)
        (projectRequest (u y) (tempAt (u y)) (lo y) (hi y) (ref y) tr) (betaJ (u y) (j y))) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have E := (W.scope t).edge (D:=fun y => D (f y)) ha hk ne (fun y => hd (f y)) H
  have old y := (H y).2 k hk _ (hA (f y))
  have step := ((W.scope t).space H).project (A₀:=fun y => A₀ (f y)) tr adj E
    (hl.scope t) (hh.scope t) (hr.scope t) (fun y => ht (f y))
    (fun y => baseAt_le_slotAt (u (f y)) k) old
  exact step.post fun _ _ hw => ⟨hw.wrote,hw.acc⟩

end WideJob
end

end BSV2.RAM.Main.Job
