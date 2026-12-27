import BSV2.LunaSelectGridEnumCore
import BSV2.LunaEdgesTargets

/-! A successor is reached exactly when some canonical code visits it. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM.Gen BSV2.SparseCount Finset
open scoped Classical

noncomputable section
variable {p d : ℕ} {b : Family p d}

def hit (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (a : Fin (points z)) (w : Fin (moveCount z β)) : Finset (AddressAt z) :=
  if visits z P β a w then {moved z P β a w} else ∅

def arrivals (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (a : Fin (points z)) : Finset (AddressAt z) := univ.biUnion (hit z P β a)

def selectArrivals (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) (a : Fin (points z)) : Finset (AddressAt z) :=
  if (code z).symm a ∈ S then arrivals z P β a else ∅

def reached (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) := univ.biUnion (selectArrivals z P β S)

theorem reached_targets (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) : reached z P β S = Row.edgeTargets (code z) P β S := by
  ext y
  unfold reached Row.edgeTargets
  constructor
  · intro hy
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hy
    have hs : (code z).symm a ∈ S := by
      by_contra hn
      simp [selectArrivals,hn] at ha
    have ha' : y ∈ arrivals z P β a := by simpa [selectArrivals,hs] using ha
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp ha'
    have hv : visits z P β a w := by
      by_contra hn
      simp [hit,hn] at hw
    have he : y = moved z P β a w := by simpa [hit,hv] using hw
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hs⟩,
      mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hv⟩,he.symm⟩⟩
  · intro hy
    obtain ⟨a,ha,hw⟩ := mem_biUnion.mp hy
    obtain ⟨w,hw,he⟩ := mem_image.mp hw
    have hs := (mem_filter.mp ha).2
    have hv : visits z P β a w := (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨a,mem_univ _,?_⟩
    simp only [selectArrivals,hs,ite_true]
    refine mem_biUnion.mpr ⟨w,mem_univ _,?_⟩
    simp only [hit,hv,ite_true,mem_singleton]
    exact he.symm
theorem reached_eq (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) : reached z P β S = Row.advance P β S :=
  (reached_targets z P β S).trans (Row.edgeTargets_eq (code z) P S)

end
end BSV2.RAM.GridRun.Job.WideJob



