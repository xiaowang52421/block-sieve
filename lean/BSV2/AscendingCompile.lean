import BSV2.AscendingRun
import BSV2.LunaSpaceAscendingInit
import BSV2.RAMMainFront

/-! The compiled command realizes the supremum as an attained worst case. It preserves the source budget including the cost of reading and writing the sorted regions. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

theorem Within.compiled [NeZero b] (h : Within b c T q) :
    ∃ K R, 6 ≤ K ∧ b ≤ K ∧ 0 < R ∧ ComputesAll b K R (compile q) ∧
      ∀ n, maximum b K R (compile q) n ≤ 160*T n := by
  let P := compile q
  let K := Machine.width 0 (c+b+6) P
  let R := Machine.slots P+2
  obtain ⟨_,hc,hf⟩ := UnitStep.static (c+b+6) P
  have hw : c+b+6 ≤ K := hc
  have hr : 0 < R := by unfold R; omega
  have hh (n : ℕ) : AnswersAt b K R P n (160*T n) := by
    intro F G
    refine ⟨Ascending.initial_exists (by omega) (modulus_lt_word n K b (by omega))
      hr F G,?_⟩
    exact h.run (by omega) (by omega) (Nat.le_add_right ..) F G
  exact ⟨K,R,by omega,by omega,hr,⟨hf,fun n =>
    ⟨(hh n).tight.1,(hh n).tight.2.1⟩⟩,fun n => (hh n).tight.2.2⟩

theorem Within.rate [NeZero b] (h : Within b c T q) (ht : Budgeted a k T) :
    ∃ K R, 6 ≤ K ∧ b ≤ K ∧ 0 < R ∧ ComputesAll b K R (compile q) ∧
      Budgeted a k (maximum b K R (compile q)) := by
  obtain ⟨K,R,hk,hb,hr,hs,hu⟩ := h.compiled
  exact ⟨K,R,hk,hb,hr,hs,(ht.scale 160).mono (Eventually.of_forall hu)⟩

end BSV2.RAM.Ascending
