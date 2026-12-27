import BSV2.RAMEmitAbsorb
import BSV2.LunaRateScanActual

/-! Turn a sparse scan into ordinary work. The explicit visits in the allowance cover the finite initial range for every fixed exponent. -/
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

open Filter
variable {j i : X → ℕ} {rev : Bool} {Q : X → Mem → Prop}

def frontier (z : WideJob p d b) (rev : Bool) (j i : ℕ) : Finset (AddressAt z) :=
  Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i

def visitsAt (z : WideJob p d b) (rev : Bool) (j i : ℕ) :=
  scanFee z (betaJ z j) (frontier z rev j i) z.val.packs

def allowanceAt (F : Provider (p^(d+1))) (z : WideJob p d b) (rev : Bool) (j i : ℕ) :=
  visitsAt z rev j i + ⌈4 * layerUnit F z j⌉₊

theorem visitsAt_zero (z : WideJob p d b) (rev : Bool) (j i : ℕ) :
    scanFee z (betaJ z j) (frontier z rev j i) 0 ≤ visitsAt z rev j i :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))) _

theorem visitsAt_work
    (ha : ∀ y, F.alpha (u y).val.n ≤ 1)
    (hs : ∀ y, sparseJ (u y) (j y)) (hi : ∀ y, i y < (ratePlans (u y)).length)
    (h : Scaled Γ (fun y => limit (u y).val.n) (fun y => visitsAt (u y) rev (j y) (i y)) Q) :
    Work Γ (fun y => allowanceAt F (u y) rev (j y) (i y)) Q := by
  refine absorb_dispatch (u:=u) h (fun _ => Nat.le_add_right ..) ?_
  intro k
  filter_upwards [scanFee_layerUnit_eventually k] with n hn
  intro y hy
  have hk := hn F (u y) hy rev (j y) (ha y) (hs y) (i y) (hi y)
  have hm := hk.trans (Nat.le_ceil (4 * layerUnit F (u y) (j y)))
  unfold allowanceAt
  apply le_trans _ (Nat.le_add_left ..)
  unfold visitsAt frontier
  exact_mod_cast hm

end WideJob
end

end BSV2.RAM.Main.Job
