import BSV2.UnitStepMachine

/-! Non-arithmetic instructions agree with the metered machine, including the two-step zero test. -/
namespace BSV2.RAM.Machine.UnitStep

private theorem metered_simple {bits R : ℕ} (pc : ℕ) (w : Data (2^bits) R) (i : Instr)
    (ho : ∀ d o a b, i ≠ Instr.op d o a b) (hz : ∀ a b, i ≠ Instr.bz a b) :
    meteredAct pc w i = (do return (← i.act pc w,1)) := by
  cases i with
  | op d o a b => exact (ho d o a b rfl).elim
  | bz a b => exact (hz a b rfl).elim
  | lit | mov | load | store | jump => rfl

private theorem dispatch_simple {P : List Instr} {bits R : ℕ}
    (w : WordState P bits R) (i : Instr)
    (ho : ∀ d o a b, i ≠ Instr.op d o a b) (hz : ∀ a b, i ≠ Instr.bz a b) :
    dispatch w i .ready = (i.act w.1.val w.2).bind (fun z => advance P z.1 z.2) := by
  cases i with
  | op d o a b => exact (ho d o a b rfl).elim
  | bz a b => exact (hz a b rfl).elim
  | lit | mov | load | store | jump =>
    simp [dispatch, Instr.act, Option.bind_assoc]

theorem control_run {P : List Instr} {bits R j c : ℕ} {i : Instr}
    {w u : WordState P bits R} {v : Data (2^bits) R}
    (hne : ∀ d o a b, i ≠ Instr.op d o a b)
    (hf : P.toArray[w.1.val]? = some i)
    (hm : meteredAct w.1.val w.2 i = some ((j,v),c))
    (ha : advance P j v = some (enter u)) : run c (enter w) = some (enter u) := by
  by_cases hz : ∃ a b, i = Instr.bz a b
  · obtain ⟨a,b,rfl⟩ := hz
    cases hr : w.2.read a with
    | none => simp [meteredAct, Instr.act, hr] at hm
    | some x =>
      simp [meteredAct, Instr.act, hr] at hm
      obtain ⟨⟨hj,hv⟩,hc⟩ := hm
      subst j
      subst v
      subst c
      have h₁ : step (enter w) = some (w, .tested (decide (x.val = 0))) := by
        simp [step, enter, hf, dispatch, hr]
      have h₂ : step (w, .tested (decide (x.val = 0))) = some (enter u) := by
        simpa [step, hf, dispatch] using ha
      exact (show run 2 (enter w) = some (enter u) by rw [run, h₁, Option.bind_some, run, h₂, Option.bind_some, run])
  · have hb : ∀ a b, i ≠ Instr.bz a b := by
      intro a b he
      exact hz ⟨a,b,he⟩
    rw [metered_simple _ _ _ hne hb] at hm
    cases hi : i.act w.1.val w.2 with
    | none => simp [hi] at hm
    | some z =>
      obtain ⟨j',v'⟩ := z
      simp [hi] at hm
      obtain ⟨⟨hj,hv⟩,hc⟩ := hm
      subst j'
      subst v'
      subst c
      have hs : step (enter w) = some (enter u) := by
        simp [step, enter, hf, dispatch_simple w i hne hb, hi, ha]
      simp [run, hs]

end BSV2.RAM.Machine.UnitStep


