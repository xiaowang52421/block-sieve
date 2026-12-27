import BSV2.LunaSpaceGridTourSum
import BSV2.LunaSpaceGridPass

/-! Uniform space, input and output contracts for a complete sweep. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {q : X → Request} {s loc src dst : X → ℕ}
variable {z : WideJob p d b} {v : Request} {β a : ℕ} {F : Kernel (p^(d+1))} {c h : ℕ}

structure TourSpace (F : Kernel (p^(d+1))) (c h : ℕ)
    (z : WideJob p d b) (v : Request) (β a : ℕ) : Prop where
  start : baseAt z ≤ a
  pos : 0 < β
  bound : β ≤ H z.val.n
  cap : Capacity F c h z
  room : ∀ i ∈ validScales (axes z) (ell z.val.n) β, FitsPass c z (dispatch z v β i) β a

structure Tour (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request)
    (s loc src dst : X → ℕ) (F : Kernel (p^(d+1))) (c h : ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  req : Express Γ q
  beta : Frozen Γ s
  address : Frozen Γ loc
  input : Frozen Γ src
  output : Frozen Γ dst
  source : ∀ y, src y + extent (u y) ≤ loc y
  target : ∀ y, dst y + extent (u y) ≤ loc y
  space : ∀ y, TourSpace F c h (u y) (q y) (s y) (loc y)

def Tour.scope (T : Tour Γ u q s loc src dst F c h) (r : Live Γ Δ g) :
    Tour Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y))
      (fun y => loc (g y)) (fun y => src (g y)) (fun y => dst (g y)) F c h :=
  ⟨T.live.trans r,T.req.scope r,T.beta.scope r,T.address.scope r,T.input.scope r,
    T.output.scope r,fun _ => T.source _,fun _ => T.target _,fun _ => T.space _⟩

theorem TourSpace.place {r : ℕ}
    (cap : Capacity F c h z) (ha : baseAt z ≤ a) (hc : a ≤ (z.val.n+2)^r)
    (ho : v.origin = a + (z.val.n+2)^(passExponent b)) (ht : v.ref < clockAt z)
    (hb : 0 < β) (hs : β ≤ H z.val.n) :
    TourSpace F (max (max c r) (passExponent b)+1) h z v β a := by
  refine ⟨ha,hb,hs,cap.raise (by omega),?_⟩
  intro i hi
  exact (fits_capacity cap (dispatch_valid v hi) rfl ha hc ho ht).2

omit [Fact p.Prime] in
theorem positive_marker (G L β i : ℕ) :
    0 < scaleWeight G L β i ↔ i ∈ validScales G L β := by
  unfold scaleWeight
  split
  · next h => exact iff_of_true (SparseCount.need_pos ..) h
  · next h => exact iff_of_false (Nat.lt_irrefl 0) h

end
end BSV2.RAM.GridRun.Job.WideJob

