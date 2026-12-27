import BSV2.LunaSectionChoice
import BSV2.LunaSectionMaps

namespace BSV2.RAM.Main.Job.WideJob
open BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime]

theorem sectionPlan_choiceIndex (z : WideJob p d b)
    (P : Layer ((engine p d b).grid z)) (hs : P.shear=false)
    (x : Address ((engine p d b).grid z)) (β : ℕ) (k : Fin ((axes z+1)^β)) :
    codeDecode k ∈ choices P β x ↔ k.val=0 :=
  sectionMono_choiceIndex P hs x k

end BSV2.RAM.Main.Job.WideJob

