import BSV2.LunaScaleForwardPair
import BSV2.LunaScaleProjection
import BSV2.LunaScaleStep

/-! Every forward prefix preserves the full action and the remaining frontier. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem forwardPair_invariant (z : WideJob p d b) (j : ℕ) (D : Plate z)
    (hD : maskPlate false (frontier z false j 0) D = D)
    (i : ℕ) (hi : i ≤ 2*clockAt z) :
    (forwardPair z j D i).1 + remaining z i (forwardPair z j D i).2 = remaining z 0 D ∧
      maskPlate false (frontier z false j i) (forwardPair z j D i).2 =
        (forwardPair z j D i).2 := by
  induction i with
  | zero =>
    simpa only [forwardPair, Prod.fst, Prod.snd, zero_add, true_and] using hD
  | succ i ih =>
    have hi' : i ≤ 2*clockAt z := by omega
    have hk : i < (sectionProgram z).length := by rw [sectionProgram_length]; omega
    obtain ⟨he, hs⟩ := ih hi'
    rw [forwardPair_succ z j i hk D]
    refine ⟨?_, forward_normal_frontier z j i hk _⟩
    change ((forwardPair z j D i).1 + badAt z false j i hk (forwardPair z j D i).2) +
      remaining z (i+1) (normalAt z false j i hk (forwardPair z j D i).2) = remaining z 0 D
    rw [add_assoc, ← forward_remaining_step z j i hk _ hs, he]

omit [Fact (1<p^(d+1))] in
theorem forward_matrixPlate_one (z : WideJob p d b) (D : Plate z) :
    matrixPlate z 1 D = D := by
  funext g o l
  change (1 : MapAt z).mulVec (fun i => D g i l) o = D g o l
  rw [Matrix.one_mulVec]

theorem forward_remaining_end (z : WideJob p d b) (D : Plate z) :
    remaining z (2*clockAt z) D = D := by
  unfold remaining
  rw [tailMap_end, forward_matrixPlate_one]

theorem forwardPair_finish (z : WideJob p d b) (j : ℕ) (D : Plate z)
    (hD : maskPlate false (frontier z false j 0) D = D) :
    (forwardPair z j D (2*clockAt z)).1 + (forwardPair z j D (2*clockAt z)).2 =
      remaining z 0 D := by
  simpa only [forward_remaining_end] using (forwardPair_invariant z j D hD _ le_rfl).1

theorem forwardPair_finish_input (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    (forwardPair z j (input z false j A) (2*clockAt z)).1 +
        (forwardPair z j (input z false j A) (2*clockAt z)).2 = output z false j A := by
  have hD : maskPlate false (frontier z false j 0) (input z false j A) = input z false j A := by
    rw [frontier_zero, maskPlate_input]
  rw [forwardPair_finish z j _ hD, remaining_input]

end
end BSV2.RAM.Main.Job.WideJob
