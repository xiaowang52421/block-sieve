import BSV2.GridRunRequest

/-! The support is supplied in the input address order. The physical order is
its radix code, so the two direction tables are identity permutations. -/
namespace BSV2.RAM.GridRun.Job
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}

def support (x : Job p d b) (_rev : Bool) (_j : ℕ) :=
  x.P.support.map (Radix.code x.P.keys).toEmbedding

def Mask (x : Job p d b) (rev : Bool) (j a : ℕ) (m : Mem) :=
  ∀ i : Fin x.P.N, m (a+i.val) = if i ∈ x.support rev j then 1 else 0

namespace WideJob

abbrev access (z : WideJob p d b) := (code z).symm
def chart (z : WideJob p d b) : Fin (points z) ≃ Fin (points z) := Equiv.refl _
def startSet (z : WideJob p d b) (_rev : Bool) (_j : ℕ) : Finset (AddressAt z) :=
  z.val.P.support

def tableAt (z : WideJob p d b) := z.val.P.N
def countAt (z : WideJob p d b) := tableAt z + (z.val.P.N+z.val.P.N)
def baseAt (z : WideJob p d b) := countAt z + 1

theorem tables : Frozen (frame p d b) (fun x => x.P.N) := by
  apply Frozen.reg 1
  · exact (((Bound.identity (frame p d b).words).raised b.C).mono
      fun x => (b.size x.key).extent)
  · intro x
    rfl

theorem cell : Frozen (frame p d b) (fun x => x.P.N+(x.P.N+x.P.N)) :=
  tables.add (tables.add tables)

theorem origin : Frozen (frame p d b) (fun x => x.P.N+(x.P.N+x.P.N)+1) :=
  cell.add (.const 1)

theorem above (z : WideJob p d b) : tableAt z ≤ countAt z := Nat.le_add_right ..

theorem startSet_iff (z : WideJob p d b) (rev : Bool) (j : ℕ) (i : AddressAt z) :
    i ∈ startSet z rev j ↔ code z i ∈ z.val.support rev j := by
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨i,h,rfl⟩
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_map.mp h
    exact (code z).injective he ▸ hk

theorem startSet_card (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    (startSet z rev j).card = z.val.P.support.card := rfl

end WideJob
end
end BSV2.RAM.GridRun.Job
