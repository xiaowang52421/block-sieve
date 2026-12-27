import BSV2.RAMEdgeScan

/-! Availability of the source bitmap across a loop writing to a separate destination. -/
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

variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

structure Bitmap (Γ : Frame X) (u : X → WideJob p d b) (addr dst size loc : X → ℕ)
    (U : ∀ i, Finset (AddressAt (u i))) : Prop where
  base : Frozen Γ addr
  lower : ∀ i, addr i + points (u i) ≤ loc i
  sep : ∀ i, Separate (addr i) (points (u i)) (dst i) (size i)
  stored : ∀ i, Flags (Γ.mem i) (addr i) ((U i).map (code (u i)).toEmbedding)

theorem Bitmap.scope (A : Bitmap Γ u addr dst size loc U) (t : Live Γ Δ g)
    (h : ∀ i, Commit (loc (g i)) (dst (g i)) (size (g i)) (Γ.mem (g i)) (Δ.mem i)) :
    Bitmap Δ (fun i => u (g i)) (fun i => addr (g i)) (fun i => dst (g i))
      (fun i => size (g i)) (fun i => loc (g i)) (fun i => U (g i)) :=
  ⟨A.base.scope t,fun _ => A.lower _,fun _ => A.sep _,
    fun i => flags_commit (A.stored _) (A.lower _) (A.sep _) (h i)⟩

theorem Bitmap.test (A : Bitmap Γ u addr dst size loc U) {a : ∀ i, Fin (points (u i))}
    (ha : Frozen Γ (fun i => (a i).val)) :
    Test Γ (fun i => (code (u i)).symm (a i) ∈ U i) :=
  flags_code_test (u:=u) (S:=U) (x:=fun i => (code (u i)).symm (a i))
    A.base (point_frozen (a:=a) ha) A.stored

end WideJob
end

end BSV2.RAM.Main.Job
