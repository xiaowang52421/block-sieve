import BSV2.LunaRateGridReachPlans
import BSV2.LunaReachGridThin
import BSV2.LunaReachSteps
import BSV2.LunaSelectGridCount

/-! The frontier after each instruction is the prefix reachability set of
the actual section program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM.Gen BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}

def frontier (z : WideJob p d b) (rev : Bool) (j i : ℕ) : Finset (AddressAt z) :=
  Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i

private theorem frontier_map {G : ℕ} {I : Fin G → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {A : Type} (ps : List (SparseCount.Layer I)) (xs : List A)
    (f : A → SparseCount.Layer I) (h : ps = xs.map f)
    (β : ℕ) (S : Finset (Address I)) (i : ℕ) (hi : i < xs.length) :
    Row.prefixReach ps β S (i+1) = Row.advance (f xs[i]) β (Row.prefixReach ps β S i) := by
  subst ps
  rw [Row.prefixReach_succ _ _ _ _ (by simpa using hi), List.getElem_map]

theorem frontier_zero (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    frontier z rev j 0 = startSet z rev j := by
  unfold frontier
  rw [Row.prefixReach]

theorem frontier_next (z : WideJob p d b) (rev : Bool) (j i : ℕ)
    (hi : i < (sectionProgram z).length) :
    frontier z rev j (i+1) =
      Row.advance (sectionStep z i hi).plan (betaJ z j) (frontier z rev j i) :=
  frontier_map (ratePlans z) (sectionProgram z) (fun x => (Tensor.emit (ambient z) x).plan)
    (ratePlans_map_program z) (betaJ z j) (startSet z rev j) i hi

theorem frontier_card_le (z : WideJob p d b) (rev : Bool) (j i : ℕ) :
    (frontier z rev j i).card ≤
      (startSet z rev j).card * (moveCount z (betaJ z j))^i :=
  Row.prefixReach_card_le (ratePlans z) (betaJ z j) (startSet z rev j) i

end
end BSV2.RAM.GridRun.Job.WideJob



