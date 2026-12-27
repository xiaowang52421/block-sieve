import BSV2.RAMMainFront
import BSV2.RAMSwitchTime
import BSV2.AppendixProductLocal

/-! Identify the actual ring relation and raw coefficients passed
to the local product implementation. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]

noncomputable section

def design (x : Job p d b) := x.ok.design d
def basis (x : Job p d b) := PowerVec.ofData x.design.data
def Q (x : Job p d b) := x.P.len x.n
def U (x : Job p d b) := x.P.e
def cells (x : Job p d b) := x.Q*x.U
def packet (x : Job p d b) := Switch.groups (p^(d+1)) x.n x.P
abbrev Index (x : Job p d b) := Fin x.packet
abbrev WideIx (x : Job p d b) := FourierData.Wide x.P x.n
abbrev FreqIx (x : Job p d b) := FourierData.Frequencies x.n x.P
def polynomialAt (x : Job p d b) := block x.n 8+4
def inverseAt (x : Job p d b) := block x.n 10

theorem rows_pos (x : Job p d b) : 0<x.Q :=
  Nat.mul_pos x.P.lanesPos (by omega)

theorem rank_pos (x : Job p d b) : 0<x.U := x.P.rankPos

theorem cells_pos (x : Job p d b) : 0<x.cells := Nat.mul_pos x.rows_pos x.rank_pos

theorem relation (x : Job p d b) : x.basis.relation=x.design.poly := by
  apply Monic.relation_eq x.basis x.rank_pos x.design.monic x.design.rank.symm
  change Polynomial.aeval (x.ok.design d).data.ξ (Seed.lifted p d x.L)=0
  rw [x.ok.gen_eq]
  change Polynomial.aeval (AdjoinRoot.root (Seed.lifted p d x.L)) (Seed.lifted p d x.L) = 0
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem raw (x : Job p d b) :
    Raw x.m x.polynomialAt (Monic.forward x.basis.relation x.U) := by
  rw [x.relation]
  exact fun i => x.tables.design.2.2.2.2.1 i.val i.isLt

theorem poly_end (x : Job p d b) : x.polynomialAt+x.U ≤ block x.n 9 := by
  have h := (Nat.add_le_add_left (Gen.plan_fit x.ok) (block x.n 8)).trans
    (Recovery.block_room x.n (by decide : 8<9))
  change block x.n 8+4+Seed.rank p (parameter x.n) ≤ _
  unfold Gen.planSize at h
  omega

theorem plan_order (x : Job p d b) : x.polynomialAt+x.U ≤ x.inverseAt :=
  x.poly_end.trans (Recovery.block_mono _ (by decide : 9≤10))

theorem inverse_end (x : Job p d b) : x.inverseAt+x.U ≤ block x.n 11 := by
  have h := Gen.plan_fit x.ok
  unfold Gen.planSize at h
  exact (Nat.add_le_add_left (show Seed.rank p (parameter x.n) ≤ gap x.n by omega) _).trans
    (Recovery.block_room _ (by decide : 10<11))

theorem config : Switch.Params (frame p d b) (p^(d+1)) (fun x => x.n) P :=
  ⟨shape,exponent,bitSpace _⟩

end
end BSV2.RAM.Main.Job
