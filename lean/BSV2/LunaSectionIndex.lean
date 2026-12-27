import BSV2.LunaSectionSteps
import BSV2.LunaSectionReverse
import BSV2.LunaSectionReverseMono

/-! The global program index determines the tick and hence its reference
matching. The transpose certificates use the same index. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Gen
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem sectionPiece_index_even (z : WideJob p d b) (j : ℕ)
    (hj : j < (sectionProgram z).length) (heven : j%2=0) :
    (sectionProgram z)[j] =
      .mono (fun i => (((engine p d b).ticks z i (j/2))).asMono) := by
  have hk : j/2 < clockAt z := by rw [sectionProgram_length] at hj; omega
  have he : j = 2*(j/2) := by omega
  generalize h : j/2 = k at *
  subst j
  exact sectionPiece_even z k hk

theorem sectionPiece_index_odd (z : WideJob p d b) (j : ℕ)
    (hj : j < (sectionProgram z).length) (hodd : j%2=1) :
    (sectionProgram z)[j] =
      .shear (fun i => (((engine p d b).ticks z i (j/2))).combine.paired) := by
  have hk : j/2 < clockAt z := by rw [sectionProgram_length] at hj; omega
  have he : j = 2*(j/2)+1 := by omega
  generalize h : j/2 = k at *
  subst j
  exact sectionPiece_odd z k hk

/-! When the global index is odd, its matching and scores are the
ones at its half-index. The equality of scores follows by rewriting
`sectionStep_reference` with that index equality. -/

theorem sectionReverseShear_reference_weight (z : WideJob p d b) (v : Request)
    (hn : v.neg=true) :
    (sectionReverseShear (ambient z) ((engine p d b).reference z v.ref)).plan.w =
      scores z v := by
  rw [sectionReverseShear_weight]
  unfold scores
  rw [hn]

theorem sectionReverseShear_reference_act (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionReverseShear (ambient z) ((engine p d b).reference z j)).act =
      (sectionStep z (2*j+1) (by rw [sectionProgram_length]; omega)).act.transpose := by
  rw [sectionReverseShear_act]
  unfold sectionStep
  rw [sectionPiece_odd z j hj]
  rfl

theorem sectionReverseMono_at (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionReverseMono (ambient z) (fun i => (((engine p d b).ticks z i j)).asMono)).act =
      (sectionStep z (2*j) (by rw [sectionProgram_length]; omega)).act.transpose := by
  rw [sectionReverseMono_act]
  unfold sectionStep
  rw [sectionPiece_even z j hj]

end
end BSV2.RAM.Main.Job.WideJob
