import BSV2.LunaMovesGridVectors
import BSV2.LunaSectionGridSheetSymbols
import BSV2.GenVanderCompile

/-! Fast geometric transforms for the grid's actual sampled rows. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Gen.Curve (rootAt)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

namespace AtScale

def toBands (e : AtScale z v β i) :=
  Hankel.forward (Curve.basis p d (samples z v)) (rootAt p d (samples z v)) e.count

def fromBands (e : AtScale z v β i) :=
  Hankel.backward (Curve.basis p d (samples z v)) (rootAt p d (samples z v)) e.count

theorem fast_encode (e : AtScale z v β i) (D : Blocks z v (blockCount z v β)) :
    e.toBands.act (vectors D) = vectors (ravel (packets D)) := by
  funext r w l
  obtain ⟨j,c,rfl⟩ : ∃ j : Fin (samples z v), ∃ c : Fin (aux z v), digit j c=r :=
    ⟨_,_,digit_join r⟩
  refine (Hankel.forward_eq (Curve.basis p d (samples z v)) _ (Curve.properties p d _).2.1
    e.count (vectors D) j c w l).trans ?_
  unfold vectors
  rw [packets_lane]
  refine sum_congr rfl fun t _ => ?_
  unfold symbol
  rw [(digit_split ..).1,(digit_split ..).2]
  rfl

theorem fast_pull (e : AtScale z v β i) (Y : Expanded z v) :
    e.fromBands.act (vectors (ravel Y)) = vectors (pullCode β Y) := by
  funext (t : Fin (blockCount z v β)) w l
  refine (Hankel.backward_eq (Curve.basis p d (samples z v)) _ (Curve.properties p d _).2.1
    e.count (vectors (ravel Y)) t w l).trans ?_
  refine Eq.trans ?_ (Hankel.sum_digit (m:=samples z v) (n:=aux z v)
    (fun r => symbol z v r t.val * vectors (ravel Y) r w l)).symm
  refine sum_congr rfl fun (j : Fin (samples z v)) _ =>
    sum_congr rfl fun (c : Fin (aux z v)) _ => ?_
  unfold symbol
  rw [(digit_split ..).1,(digit_split ..).2]
  rfl

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob
