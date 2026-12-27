import BSV2.RAMEmitActual
import BSV2.RAMScaledBranch

/-! Recover the clock reference by word division and retain the bound for the exact synchronized step. -/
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

open SparseCount (choices codeDecode)
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {j : X → ℕ} [Fact (1<p^(d+1))]

omit [Fact (1<p^(d+1))] in
theorem Enumeration.congr {P' : ∀ i, AxisPlan (u i)} {M' : ∀ i, MapAt (u i)}
    (h : Enumeration Γ u P M s) (hp : ∀ i, P i = P' i) (hm : ∀ i, M i = M' i) :
    Enumeration Γ u P' M' s :=
  (funext hp : P=P') ▸ (funext hm : M=M') ▸ h

structure Round (Γ : Frame X) (u : X → WideJob p d b) (j s : X → ℕ) where
  phase : Phase Γ u (fun i => j i / 2) s
  step : Frozen Γ j
  valid : ∀ i, j i < (sectionProgram (u i)).length

def Round.scope (L : Round Γ u j s) (v : Live Γ Δ g) :
    Round Δ (fun i => u (g i)) (fun i => j (g i)) (fun i => s (g i)) :=
  ⟨L.phase.scope v,L.step.scope v,fun _ => L.valid _⟩

def makeRound (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hj : Frozen Γ j) (hi : ∀ i, j i < (sectionProgram (u i)).length)
    (hs : Frozen Γ s) (small : ∀ i, s i ≤ H (u i).val.n)
    (hw : Frozen Γ (fun i => moveCount (u i) (s i))) :
    Round Γ u j s := by
  refine ⟨⟨t,fun _ _ _ v => (hj v).div (.const 2),?_,hs,small,hw⟩,hj,hi⟩
  intro i
  have h := hi i
  rw [sectionProgram_length] at h
  omega

end WideJob
end

end BSV2.RAM.Main.Job
