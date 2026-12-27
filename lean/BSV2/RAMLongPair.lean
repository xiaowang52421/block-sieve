import BSV2.RAMLongMath

/-! The adjoint at the requested labels is the transpose of the
corresponding masked forward map, including all deposits and padding. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
abbrev RingOf (p d : ℕ) := ZMod (p^(d+1))

def dual (x : Job p d b) (A : x.Rows) : x.Rows :=
  fun z => maskedTransform x.basis x.design.data.F.forwardMatrix
    (x.support true z.1.val) (fun i => A (z.1,z.2.1,z.2.2.1,i)) z.2.2.2

def wantedRows (x : Job p d b) (z : BSV2.Small x.n → RingOf p d) : x.Rows :=
  send x.wanted (lanes_pos ..) z

theorem dual_eq (x : Job p d b) (z : BSV2.Small x.n → RingOf p d) :
    x.readBand (x.dual (x.wantedRows z)) =
      x.design.data.allWaves x.n x.space.labels.C z := by
  funext ⟨k,w,a⟩
  exact run_layer x.design.data x.wanted (lanes_pos (p^(d+1)) (H x.n)) z w k a

theorem dual_pair (x : Job p d b) (A B : x.Rows) :
    pairing (x.dual A) B = pairing A (x.pass true B) := by
  rw [pairing,pairing,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  exact x.transform_pair j.val (fun t => A (j,s,i,t)) (fun t => B (j,s,i,t))

theorem band_pair (x : Job p d b) (A : x.Rows) (y : x.Band) :
    pairing (x.readBand A) y = pairing A (x.asRows y) :=
  (pairing_swap ..).trans ((deposit_sum (site (P:=x.P) (lanes_pos ..)) y A).symm.trans
    (pairing_swap ..))

theorem pick_pair (x : Job p d b) (z : BSV2.Small x.n → RingOf p d) (C : x.Rows) :
    pairing (x.wantedRows z) C = pairing z (x.pull C) :=
  deposit_sum (site (P:=x.P) (lanes_pos ..) ∘ x.wanted.address x.P) z C

theorem backward_spec (x : Job p d b) (y : x.Band) :
    x.adjoint y (x.pass true (x.asRows y)) := by
  intro z
  rw [← x.dual_eq]
  symm
  exact (x.band_pair _ y).trans ((x.dual_pair _ _).trans (x.pick_pair _ _))

end

end BSV2.RAM.Main.Job
