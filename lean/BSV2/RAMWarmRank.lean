import BSV2.RAMWarmPermutation
import BSV2.GenWeights

/-! Equality of multiplication coefficients of the live Fourier design and
the generated extension, including the explicit change of rank. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

abbrev ambient (z : WideJob p d b) := (settings (p:=p) (b:=b) (d:=d)).field d |>.basis z

theorem rank_shift (z : WideJob p d b) :
    z.val.U=(Seed.lifted p d z.val.L).natDegree :=
  z.val.design.rank

theorem same_generator (z : WideJob p d b) : (ambient z).T=z.val.basis.T :=
  (AdjoinRoot.powerBasis'_gen (Seed.lifted_ok (p:=p) (d:=d) z.val.ok.smooth.1).1).trans
    (z.val.ok.gen_eq d).symm

theorem same_coordinate (z : WideJob p d b) (i : Fin z.val.U)
    (u : Seed.RingAt p d z.val.L) :
    (ambient z).encode u (Fin.cast (rank_shift z) i) = z.val.basis.encode u i :=
  (setup_coord z.val.ok d i.val i.isLt u).symm

theorem same_product (z : WideJob p d b) (u : Seed.RingAt p d z.val.L)
    (i j : Fin z.val.U) :
    (ambient z).rho u (Fin.cast (rank_shift z) i) (Fin.cast (rank_shift z) j) =
      z.val.basis.rho u i j := by
  unfold PowerVec.rho
  rw [same_generator,same_coordinate]
  rfl

end

end BSV2.RAM.Main.Job
