import BSV2.RAMEdgeBitmap
import BSV2.LunaReachMarkCandidate
import BSV2.LunaReachMarkClear

/-! Reachability uses the same code enumeration as the numeric step. A repeated write to one marked address is harmless. -/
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
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

structure Trail (Γ : Frame X) (u : X → WideJob p d b) (addr dst loc : X → ℕ)
    (U : ∀ i, Finset (AddressAt (u i))) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  flags : Bitmap Γ u addr dst (fun i => points (u i)) loc U
  write : Frozen Γ dst
  temp : Frozen Γ loc
  hi : ∀ i, dst i + points (u i) ≤ loc i

def Trail.scope (T : Trail Γ u addr dst loc U) (t : Live Γ Δ g)
    (h : ∀ i, Commit (loc (g i)) (dst (g i)) (points (u (g i))) (Γ.mem (g i)) (Δ.mem i)) :
    Trail Δ (fun i => u (g i)) (fun i => addr (g i)) (fun i => dst (g i))
      (fun i => loc (g i)) (fun i => U (g i)) :=
  ⟨T.live.trans t,T.flags.scope t h,T.write.scope t,T.temp.scope t,fun _ => T.hi _⟩

def hit (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (a : Fin (points z)) (w : Fin (moveCount z β)) : Finset (AddressAt z) :=
  if visits z P β a w then {moved z P β a w} else ∅

def arrivals (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (a : Fin (points z)) : Finset (AddressAt z) := univ.biUnion (hit z P β a)

theorem Trail.mark (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s)
    (ha : Frozen Γ (fun i => (a i).val)) :
    MarksSet Γ u dst loc (fun i => ∑ _ : Fin (moveCount (u i) (s i)), (0+1:ℕ))
      (fun i => arrivals (u i) (P i) (s i) (a i)) := by
  refine MarksSet.biUnion (u:=u) (U:=fun _ _ => 0)
    (K:=fun i => hit (u i) (P i) (s i) (a i)) N.count ?_
  intro Y Δ f t H w hw
  have L := T.scope t H
  exact MarksSet.candidate (a:=fun i => a (f i)) (w:=w) (N.scope t) L.live (ha.scope t)
    hw L.write L.temp L.hi

end WideJob
end

end BSV2.RAM.Main.Job
