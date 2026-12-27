import BSV2.UnitStepMachine

/-! Composition and uniqueness of successful unit-step executions. -/
namespace BSV2.RAM.Machine.UnitStep

variable {P : List Instr} {bits R t d : ℕ}

theorem run_append {x y z : Configuration P bits R}
    (h : run t x = some y) (h' : run d y = some z) : run (t+d) x = some z := by
  induction t generalizing x with
  | zero =>
    have he : x = y := by simpa only [run, Option.some.injEq] using h
    subst x
    simpa only [Nat.zero_add] using h'
  | succ t ih =>
    cases hs : step x with
    | none => simp only [run, hs, Option.bind_none, reduceCtorEq] at h
    | some u =>
      have hu : run t u = some y := by simpa only [run, hs, Option.bind_some] using h
      simpa only [Nat.succ_add, run, hs, Option.bind_some] using ih hu

private theorem step_stop (y : Data (2^bits) R) :
    step (enter (stop P y)) = none := by
  simp [step, enter, stop]

private theorem end_unique {s : Configuration P bits R} {y z : Data (2^bits) R}
    (h : run t s = some (enter (stop P y)))
    (h' : run d s = some (enter (stop P z))) : d = t ∧ z = y := by
  induction t generalizing s d z with
  | zero =>
    have he : s = enter (stop P y) := by simpa only [run, Option.some.injEq] using h
    subst s
    cases d with
    | zero =>
      have he : enter (stop P y) = enter (stop P z) := by
        simpa only [run, Option.some.injEq] using h'
      exact ⟨rfl, (congrArg (fun w : Configuration P bits R => w.1.2) he).symm⟩
    | succ d => simp only [run, step_stop, Option.bind_none, reduceCtorEq] at h'
  | succ t ih =>
    cases hs : step s with
    | none => simp only [run, hs, Option.bind_none, reduceCtorEq] at h
    | some u =>
      have hu : run t u = some (enter (stop P y)) := by
        simpa only [run, hs, Option.bind_some] using h
      cases d with
      | zero =>
        have he : s = enter (stop P z) := by simpa only [run, Option.some.injEq] using h'
        rw [he, step_stop] at hs
        contradiction
      | succ d =>
        have hv : run d u = some (enter (stop P z)) := by
          simpa only [run, hs, Option.bind_some] using h'
        obtain ⟨hd, hz⟩ := ih hu hv
        exact ⟨congrArg Nat.succ hd, hz⟩

theorem StopsAfter.unique {x y z : Data (2^bits) R}
    (h : StopsAfter P x y t) (h' : StopsAfter P x z d) : d = t ∧ z = y :=
  end_unique h h'

end BSV2.RAM.Machine.UnitStep
