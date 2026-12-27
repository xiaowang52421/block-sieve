import BSV2.RAMCRTComponent

/-! All components see the same original table and correction columns.
Their only shared output is the accumulator, below the work blocks. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

variable {B : ℕ} {m u : Mem} {F G : ℕ → ZMod b}

theorem Job.Region.finished (z : Recovery.Space n b S B) (h : Job.Region n 7 m u)
    (hf : Recovery.Finished m z.labels F G) : Recovery.Finished u z.labels F G := by
  obtain ⟨r,hk⟩ := h
  have e := Preparation.ready_left hf.ready z.upper hk
    ((Recovery.origin n).symm.le.trans (Recovery.block_mono n (by decide)))
  exact ⟨⟨e,ArrayAt.left hf.trim hk (z.reduce_room (by decide)),
    hf.massF.left hk (Recovery.gap_vec n (by decide)),
    hf.massG.left hk (Recovery.gap_vec n (by decide)),
    hf.tailF.left hk (Recovery.gap_vec n (by decide)),
    hf.tailG.left hk (Recovery.gap_vec n (by decide))⟩,
    hf.bigArgs.left hk (Recovery.gap_vec n (by decide)),
    hf.correction.left hk (Recovery.gap_vec n (by decide))⟩

namespace CRT
open Recovery (fillTime)

def Accumulates (a : ℕ → ℕ) (I : Finset (Part b)) (k : ℕ) (T : ℕ → ℕ) (c : Cmd) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) → Resolution n (resolution a n) →
    ∀ B, (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b (resolution a n) B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Recovery.Finished m z.labels F G →
        ∃ w, Cmd.Runs m (context s a n) B (T n) w c ∧ Region n 7 m w ∧
          Prefix.Input w n (block n 7) (partialSum I z.labels F G)

def ExistsSum (a : ℕ → ℕ) (I : Finset (Part b)) :=
  ∃ (k j : ℕ) (T : ℕ → ℕ) (c : Cmd), Budgeted a j T ∧ Accumulates a I k T c

theorem small_cost (a : ℕ → ℕ) (j : ℕ) : Budgeted a 0 (fun n => fillTime n j) := by
  apply Budgeted.linear a (j+11)
  exact Eventually.of_forall fun n => by unfold fillTime; nlinarith

end CRT

end BSV2.RAM.Main
