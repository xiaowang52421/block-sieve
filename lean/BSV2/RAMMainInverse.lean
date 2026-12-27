import BSV2.RAMMainField

/-! The reciprocal of the reversed defining polynomial is
prepared once in block 10, before any large frequency loops. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}

def Prepared (x : Job p d b) (w : Mem) :=
  Tables w x.inverseAt x.polynomialAt x.U x.basis.relation

theorem Prepared.left {x : Job p d b} {m w : Mem} {a r : ℕ}
    (h : x.Prepared m) (hk : Keeps a r m w) (he : block x.n 11≤a) : x.Prepared w :=
  Tables.transfer h hk (x.inverse_end.trans he)
    (x.poly_end.trans ((Recovery.block_mono _ (by decide : 9≤11)).trans he))

theorem polyAddr : Frozen (frame p d b) polynomialAt :=
  (address (by decide : 8<14)).add (.const 4)

theorem invAddr : Frozen (frame p d b) inverseAt := address (by decide : 10<14)

theorem inverse :
    Work (frame p d b) (fun x => inverseTime x.U)
      (fun x w => Keeps x.inverseAt x.U x.m w ∧ x.Prepared w) := by
  let q := p^(d+1)
  have args : Ports (frame p d b) (fun x => [x.U,x.polynomialAt,x.inverseAt]) :=
    .cons shape.rank.num (.cons polyAddr.num (.cons invAddr.num .nil))
  have peak := (block_wide (p:=p) (d:=d) (b:=b) (by decide : 11≤14)).max (.const (q*q+2*q))
  apply Work.call (inverseSeries q) args peak
  intro x
  have e : x.basis.relation.natDegree=x.U := by
    rw [x.relation]
    exact x.design.rank.symm
  exact prepare _ (le_max_right _ _) x.raw x.plan_order
    (x.inverse_end.trans (le_max_left _ _)) e

end BSV2.RAM.Main.Job
