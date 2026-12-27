import BSV2.LunaMovesGridProducts
import BSV2.LunaEdgesGridSheetFlat
import BSV2.RAMVanderReady

/-! Header and coefficient bank for the actual geometric transform. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
open Gen.Curve (rootAt)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β a : ℕ} {m : Mem}

def preparedAt (z : WideJob p d b) (v : Request) (a : ℕ) (w : Mem) :=
  Hankel.bank (Curve.basis p d (samples z v)) (rootAt p d _) (samples z v) a w

def title (z : WideJob p d b) (v : Request) (β a : ℕ) (m : Mem) :=
  m a=blockCount z v β ∧ m (a+1)=samples z v ∧ m (a+1+1)=aux z v ∧
    preparedAt z v (a+1+1+1) m

end
end BSV2.RAM.GridRun.Job.WideJob
