import BSV2.RAMMainMiddle

/-! The mathematical interface to the two sparse transforms. It speaks
only of active inputs and of the transpose tested against every requested
input, so the proof applies to programs with different internal routings. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def pull (x : Job p d b) (C : x.Rows) : BSV2.Small x.n → ZMod (p^(d+1)) :=
  C ∘ site (lanes_pos ..) ∘ x.wanted.address x.P

def primal (x : Job p d b) (T : ℕ → ZMod (p^(d+1))) (A : x.Rows) :=
  x.readBand A = x.design.data.allWaves x.n x.space.labels.A (onSmall x.n T)

def adjoint (x : Job p d b) (t : x.Band) (C : x.Rows) : Prop :=
  ∀ z : ℕ → ZMod (p^(d+1)),
    pairing (onSmall x.n z) (x.pull C) =
      pairing (x.design.data.allWaves x.n x.space.labels.C (onSmall x.n z)) t

variable {x : Job p d b} {A B C : x.Rows} {F G : ℕ → ZMod (p^(d+1))}

theorem primal.product_eq (ha : x.primal F A) (hb : x.primal G B) :
    x.product (x.readBand A) (x.readBand B) =
      x.design.data.withoutThird x.space.labels x.kernel F G := by
  unfold primal at ha hb
  have he (T : ℕ → ZMod (p^(d+1))) :
      x.design.data.allWaves x.n x.space.labels.A (onSmall x.n T) =
      fun i => x.design.data.scanWord x.n x.space.labels.A T i.1.val i.2 :=
    funext (x.design.data.allWaves_eq _ _)
  rw [ha,hb,he F,he G]
  rfl

theorem exact_main (ha : x.primal F A) (hb : x.primal G B)
    (hc : x.adjoint (x.product (x.readBand A) (x.readBand B)) C) :
    ∀ i ∈ initial x.n.sqrt, offSmall (x.pull C) i = fastMain x.space.labels F G i := by
  suffices h : ∀ i ∈ initial x.n.sqrt, offSmall (x.pull C) i =
      mainPart x.space.labels F G i from
    fun i hi => (h i hi).trans (fastMain_eq ..).symm
  apply x.design.data.transpose_spec
  intro z
  have h := hc z
  rw [pairing_small,ha.product_eq hb] at h
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ (z i))).trans
    (h.trans (x.design.data.withoutThird_eq _ _ _ _ _ (period_cap x.design x.ok.resolution)))

end

end BSV2.RAM.Main.Job
