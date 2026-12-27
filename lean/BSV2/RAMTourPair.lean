import BSV2.RAMTourSigns
import BSV2.LunaSelectOutliers

/-! The two disjoint signs give the entire exceptional projection, with its transpose obtained in the opposite order. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

def bothFee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :=
  tourFee F h z {v with neg:=false} β + tourFee F h z {v with neg:=true} β

def bothValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) :=
  tourValue z {v with neg:=false} β adj D + tourValue z {v with neg:=true} β adj D

omit [Fact (1<p^(d+1))] in
theorem Ongoing.next {x y : ℕ} {D A B : Plate z} {w' : Mem}
    (r : Ongoing z x y a D A m w) (s : Ongoing z x y a D B w w') :
    Ongoing z x y a D B m w' :=
  ⟨r.wrote.trans s.wrote,s.state,s.input,s.acc⟩

theorem both_value (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z)
    (hb : 0 < β) (hr : 2^SparseCount.root (axes z) (ell z.val.n) β ≤ axes z) :
    bothValue z v β adj D = portion z v adj (Coding.strip (rankAt z) (outliers z v β)) D := by
  rw [outliers_eq_abnormal]
  exact sum_portions_abnormal z v adj (outlierLayer z v) rfl rfl β hb hr D

end WideJob
end

end BSV2.RAM.Main.Job
