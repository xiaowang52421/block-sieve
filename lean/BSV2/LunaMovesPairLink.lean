import BSV2.LunaMovesLower

/-! Every selected lower representative is a valid forward shear move. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount
variable {A : Type} [Fintype A] [DecidableEq A] (M : Match A)

theorem lower_paired_ne_iff (x : A) :
    lower M.paired x ≠ x ↔ ¬ primary M x := by
  rw [lower_paired_eq, ← predecessor_none]
  cases he : predecessor M x with
  | none => simp
  | some y =>
    have hy := predecessor_iff.mp he
    have hne : y ≠ x := by
      intro e
      subst y
      have hf := M.free _ _ hy
      rw [hy] at hf
      contradiction
    simp [hne]

variable {G b : ℕ} {I : Fin G → Type}

theorem pairPlan_next_link (T : Pairs I) (u : Address I) (c : Code G b) :
    (pairPlan T).link u (SparseCount.next (pairPlan T) u c) := by
  apply (Layer.shear_link rfl _ _).mpr
  intro i
  by_cases hi : i ∈ codeSet c
  · have h : pairEntry (T i) (lower (T i) (u i)) (u i) := by
      refine ⟨?_, ?_⟩
      · simp [lower, zeroAt]
      · have hd : digit (T i) ((T i).split (lower (T i) (u i))) = 0 := by
          unfold lower zeroAt
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hd]
        exact Nat.zero_le _
    simpa [SparseCount.next, pairPlan, hi] using pair_move (T i) h
  · exact Or.inl (by simp [SparseCount.next, pairPlan, hi])

end BSV2.RAM.Gen

