import BSV2.PaperModel

/-! Compile a given source command with the fixed compiler. Its proved source budget controls the maximum number of individual transitions, including the extra control steps. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

theorem compiled_time {c : ℕ} {q : Cmd} {T : ℕ → ℕ} (hb : 2 ≤ b)
    (h : CorrectWithin b c T q) :
    let P := Machine.compile q
    let K := Machine.width b c P
    let R := Machine.slots P+1
    Solves b K R P ∧ ∀ n, (quotients n).card ≤ worstTime b K R P n ∧
      worstTime b K R P n ≤ 160*T n := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨hc,hm,hw⟩ := (Machine.program (correctWithin_iff_tablesWithin.mp h)).maximum
  have hr := (Exact.runs ⟨hc,hm⟩ hb)
  obtain ⟨hs,he⟩ := UnitStep.solved hr
  refine ⟨hs,fun n => ?_⟩
  rw [he]
  refine ⟨hr.output_lower hb n, (hr.2 n).2.2.trans ?_⟩
  exact (Nat.mul_le_mul_left 4 (hw n)).trans_eq (by ring)

theorem compiled_rate {c : ℕ} {q : Cmd} {T a : ℕ → ℕ} (hb : 2 ≤ b)
    (h : CorrectWithin b c T q) (ht : Budgeted a k T) :
    let P := Machine.compile q
    let K := Machine.width b c P
    let R := Machine.slots P+1
    Solves b K R P ∧ (∀ n, (quotients n).card ≤ worstTime b K R P n) ∧
      Budgeted a k (worstTime b K R P) := by
  obtain ⟨hs,hm⟩ := compiled_time hb h
  exact ⟨hs,fun n => (hm n).1,(ht.scale 160).mono (Eventually.of_forall fun n => (hm n).2)⟩

end BSV2.Paper
