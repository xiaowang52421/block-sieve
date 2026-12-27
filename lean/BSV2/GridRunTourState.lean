import BSV2.GridRunPrior
import BSV2.LunaSpaceGridTourSetup
import BSV2.LunaSpaceGridTourCommit

/-! A partial scale sum leaves the input plate unchanged. Both signs retain the same origin and the same protected part of memory. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
open SparseCount (validScales)
variable {src : X → ℕ}

structure DisjointTour (z : WideJob p d b) (src dst : ℕ) : Prop where
  tables : baseAt z ≤ dst
  apart : Separate src (extent z) dst (extent z)

structure Ongoing (z : WideJob p d b) (src dst a : ℕ) (D A : Plate z) (m w : Mem) : Prop where
  wrote : Commit a dst (extent z) m w
  state : Prior z w
  input : Groups (code z) w src D
  acc : Groups (code z) w dst A


theorem start_tour {D A : Plate z} {x y : ℕ}
    (r : Prior z m) (s : Groups (code z) m x D) (t : Groups (code z) m y A) :
    Ongoing z x y a D A m m := ⟨Commit.refl _ _ _ _,r,s,t⟩

theorem Ongoing.update {x y : ℕ} {D A B : Plate z} {w' : Mem}
    (r : Ongoing z x y a D A m w)
    (sep : DisjointTour z x y) (hx : x + extent z ≤ a) (hy : y + extent z ≤ a)
    (h : Commit a y (extent z) w w' ∧ Groups (code z) w' y B) :
    Ongoing z x y a D B m w' :=
  ⟨r.wrote.trans h.1,r.state.advance (h.1.stay ((Nat.le_add_right ..).trans hy)) sep.tables,
    h.1.preserve r.input hx sep.apart,h.2⟩

def running (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) (i : ℕ) := A + ∑ j ∈ range i, stepValue z v β adj D j

theorem running_zero (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) : running z v β adj D A 0 = A := by
  rw [running,range_zero,sum_empty,add_zero]

theorem running_succ (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) (i : ℕ) :
    running z v β adj D A (i+1) = running z v β adj D A i + stepValue z v β adj D i := by
  rw [running,running,sum_range_succ,add_assoc]

theorem running_last (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) : running z v β adj D A (ell z.val.n+1) = A + tourValue z v β adj D := by
  rw [running,tour_value]

def AtIndex (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (x y a : ℕ) (D A : Plate z) (m : Mem) (i : ℕ) :=
  Ongoing z x y a D (running z v β adj D A i) m

def bothFee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :=
  tourFee F h z {v with neg:=false} β + tourFee F h z {v with neg:=true} β

def bothValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) :=
  tourValue z {v with neg:=false} β adj D + tourValue z {v with neg:=true} β adj D

theorem Ongoing.next {x y : ℕ} {D A B : Plate z} {w' : Mem}
    (r : Ongoing z x y a D A m w) (s : Ongoing z x y a D B w w') :
    Ongoing z x y a D B m w' :=
  ⟨r.wrote.trans s.wrote,s.state,s.input,s.acc⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
