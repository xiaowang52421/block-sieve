import BSV2.LunaSectionGridInputNumbers

/-! The alphabet bound may be chosen as the largest actual axis. A singleton
padding axis does not change the volume. -/
namespace BSV2.RAM.GridRun.Input
open Finset
noncomputable section
variable {p d : ℕ}

def axisMax (x : Input p d) : ℕ :=
  Finset.univ.sup (fun i : Fin x.G => Fintype.card (x.I i))

theorem axis_le_max (x : Input p d) (i : Fin x.G) :
    Fintype.card (x.I i) ≤ x.axisMax :=
  Finset.le_sup (f := fun j : Fin x.G => Fintype.card (x.I j)) (Finset.mem_univ i)

theorem axisMax_le {x : Input p d} {m : ℕ}
    (h : ∀ i, Fintype.card (x.I i) ≤ m) : x.axisMax ≤ m :=
  Finset.sup_le (fun i _ => h i)

theorem axis_le_N (x : Input p d) [∀ i, Nonempty (x.I i)] (i : Fin x.G) :
    Fintype.card (x.I i) ≤ x.N := by
  classical
  change Fintype.card (x.I i) ≤ Fintype.card (SparseCount.Address x.I)
  apply Fintype.card_le_of_surjective (fun z : SparseCount.Address x.I => z i)
  intro v
  refine ⟨Function.update (fun j => Classical.choice (inferInstance : Nonempty (x.I j))) i v, ?_⟩
  simp

theorem axisMax_le_N (x : Input p d) [∀ i, Nonempty (x.I i)] : x.axisMax ≤ x.N :=
  axisMax_le (axis_le_N x)

def withAxisMax (x : Input p d) : Input p d := { x with F := x.axisMax }

theorem withAxisMax_arity (x : Input p d) (i : Fin x.G) :
    Fintype.card (x.I i) ≤ x.withAxisMax.F := axis_le_max x i

theorem withAxisMax_stride (x : Input p d) [∀ i, Nonempty (x.I i)] :
    x.withAxisMax.F ≤ x.withAxisMax.N := axisMax_le_N x

end
end BSV2.RAM.GridRun.Input