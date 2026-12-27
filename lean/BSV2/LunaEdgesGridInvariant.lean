import BSV2.LunaEdgesGridLaws
import BSV2.GridRunOutcome

/-! A forward prefix carries the exceptional sum and the surviving plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

def forwardPair (z : WideJob p d b) (j : ℕ) (D : Plate z) : ℕ → Plate z × Plate z
  | 0 => (0, D)
  | i+1 =>
    if hi : i < (sectionProgram z).length then
      let v := forwardPair z j D i
      (v.1 + badAt z false j i hi v.2, normalAt z false j i hi v.2)
    else forwardPair z j D i

omit [Fact p.Prime] in
 theorem forwardPair_zero (z : WideJob p d b) (j : ℕ) (D : Plate z) :
    forwardPair z j D 0 = (0, D) := rfl

omit [Fact p.Prime] in
 theorem forwardPair_succ (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    forwardPair z j D (i+1) =
      ((forwardPair z j D i).1 + badAt z false j i hi (forwardPair z j D i).2,
        normalAt z false j i hi (forwardPair z j D i).2) := by
  rw [forwardPair]
  simp only [hi,dite_true]

omit [Fact p.Prime] in
 theorem forwardPair_stop (z : WideJob p d b) (j i : ℕ)
    (hi : ¬ i < (sectionProgram z).length) (D : Plate z) :
    forwardPair z j D (i+1) = forwardPair z j D i := by
  rw [forwardPair]
  simp only [hi,dite_false]

omit [Fact p.Prime] in
 theorem forwardPair_invariant (z : WideJob p d b) (j : ℕ) (D : Plate z)
    (hD : maskPlate false (frontier z false j 0) D = D)
    (i : ℕ) (hi : i ≤ 2*clockAt z) :
    (forwardPair z j D i).1 + remaining z i (forwardPair z j D i).2 = remaining z 0 D ∧
      maskPlate false (frontier z false j i) (forwardPair z j D i).2 =
        (forwardPair z j D i).2 := by
  induction i with
  | zero =>
    simpa only [forwardPair,Prod.fst,Prod.snd,zero_add,true_and] using hD
  | succ i ih =>
    have hi' : i ≤ 2*clockAt z := by omega
    have hk : i < (sectionProgram z).length := by rw [sectionProgram_length]; omega
    obtain ⟨he,hs⟩ := ih hi'
    rw [forwardPair_succ z j i hk D]
    refine ⟨?_,normalAt_frontier z j i hk _⟩
    change ((forwardPair z j D i).1 + badAt z false j i hk (forwardPair z j D i).2) +
      remaining z (i+1) (normalAt z false j i hk (forwardPair z j D i).2) = remaining z 0 D
    rw [add_assoc,← remaining_step z j i hk _ hs,he]

omit [Fact p.Prime] in
 theorem remaining_zero (z : WideJob p d b) (D : Plate z) :
    remaining z 0 D = fullImage z false D := rfl

omit [Fact p.Prime] in
 theorem forwardPair_finish (z : WideJob p d b) (j : ℕ) (D : Plate z)
    (hD : inputReady z false D) :
    (forwardPair z j D (2*clockAt z)).1 + (forwardPair z j D (2*clockAt z)).2 =
      fullImage z false D := by
  have hs : maskPlate false (frontier z false j 0) D = D := by
    rw [frontier_zero]
    exact hD rfl
  simpa only [remaining_end,remaining_zero] using (forwardPair_invariant z j D hs _ le_rfl).1

omit [Fact p.Prime] in
 theorem backAt_zero (z : WideJob p d b) (j : ℕ) (D : Plate z) :
    backAt z j 0 D = maskPlate false z.val.P.support (fullImage z true D) := by
  unfold backAt
  rw [frontier_zero]
  change maskPlate false z.val.P.support (matrixPlate z (tailMap z 0).transpose D) = _
  rw [tailMap_start_transpose]
  rfl

end
end BSV2.RAM.GridRun.Job.WideJob


