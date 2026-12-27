import BSV2.RAMSheetVectors
import BSV2.GenVanderCompile

/-! Specialize the fast geometric algorithm to the actual packed code and its transpose. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
variable {g : Fin v.groups} {l : Fin z.val.lanes}
open Appendix.Product.Machine (Vectors)
open Gen.Curve (rootAt)
omit [Fact (1<p^(d+1))]

namespace AtScale

def toBands (e : AtScale z v β i) :=
  Hankel.forward (Curve.basis p d _) (rootAt p d (samples z v)) e.count

def fromBands (e : AtScale z v β i) :=
  Hankel.backward (Curve.basis p d _) (rootAt p d (samples z v)) e.count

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
  refine sum_congr rfl fun (j : Fin (samples z v)) _ => sum_congr rfl fun (c : Fin (aux z v)) _ => ?_
  unfold symbol
  rw [(digit_split ..).1,(digit_split ..).2]
  rfl

end AtScale

end WideJob
end

end BSV2.RAM.Main.Job
