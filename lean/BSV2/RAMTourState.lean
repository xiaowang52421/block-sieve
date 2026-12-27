import BSV2.RAMTourStep

/-! The source, address tables and the running sum can coexist below the temporary buffers. A committed update preserves all data still needed. -/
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

structure DisjointTour (z : WideJob p d b) (src dst : ℕ) : Prop where
  tables : baseAt z ≤ dst
  apart : Separate src (extent z) dst (extent z)

structure Ongoing (z : WideJob p d b) (src dst a : ℕ) (D A : Plate z) (m w : Mem) : Prop where
  wrote : Commit a dst (extent z) m w
  state : Prior z w
  input : Groups (code z) w src D
  acc : Groups (code z) w dst A

omit [Fact (1<p^(d+1))]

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

end WideJob
end

end BSV2.RAM.Main.Job
