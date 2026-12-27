import BSV2.LunaEdgesAt

/-! The accumulated and remaining plates of the forward section. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

def forwardPair (z : WideJob p d b) (j : ℕ) (D : Plate z) : ℕ → Plate z × Plate z
  | 0 => (0, D)
  | i+1 =>
    if hi : i < (sectionProgram z).length then
      let v := forwardPair z j D i
      (v.1 + badAt z false j i hi v.2, normalAt z false j i hi v.2)
    else forwardPair z j D i

theorem forwardPair_zero (z : WideJob p d b) (j : ℕ) (D : Plate z) :
    forwardPair z j D 0 = (0, D) := rfl

theorem forwardPair_succ (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    forwardPair z j D (i+1) =
      ((forwardPair z j D i).1 + badAt z false j i hi (forwardPair z j D i).2,
        normalAt z false j i hi (forwardPair z j D i).2) := by
  rw [forwardPair]
  simp only [hi, dite_true]

theorem forwardPair_stop (z : WideJob p d b) (j i : ℕ)
    (hi : ¬ i < (sectionProgram z).length) (D : Plate z) :
    forwardPair z j D (i+1) = forwardPair z j D i := by
  rw [forwardPair]
  simp only [hi, dite_false]

end
end BSV2.RAM.Main.Job.WideJob
