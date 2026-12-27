import BSV2.GridRunBuffers

/-! The input plate occupies the first slot of an otherwise uninitialized buffer. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d}

def seedBuffer (z : WideJob p d b) (D : Plate z) : Buffers z := putAt (emptyAt z) 0 D

theorem seed_stores {z : WideJob p d b} {rev : Bool} {j : ℕ} {m : Mem} {D : Plate z}
    (hr : ResidentRows z rev j m) (hd : Groups (code z) m (slotAt z 0) D) :
    Stores z rev j (seedBuffer z D) m := by
  refine ⟨hr,?_⟩
  intro k hk E hE
  by_cases h : k = 0
  · subst k
    simp only [seedBuffer, putAt, ↓reduceIte, Option.some.injEq] at hE
    subst E
    exact hd
  · simp only [seedBuffer, putAt, h, ↓reduceIte, emptyAt] at hE
    cases hE
end
end BSV2.RAM.GridRun.Job.WideJob

