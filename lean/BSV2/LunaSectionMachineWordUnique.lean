import BSV2.LunaSectionMachineWordArray

/-! The finite-word transition is deterministic even for executions which
are not known to match the natural-number specification. -/
namespace BSV2.RAM.Machine
variable {bits R : ℕ} {P : List Instr} {code : Array Instr}
  {x : State P (2^bits) R} {v v' : Data (2^bits) R}

theorem wordRun_add (t u : ℕ) (x : State P (2^bits) R) :
    wordRun P (t+u) x = (wordRun P t x).bind (wordRun P u) := by
  induction t generalizing x with
  | zero => simp only [Nat.zero_add,wordRun,Option.bind_some]
  | succ t ih =>
    rw [Nat.succ_add]
    simp only [wordRun,Option.bind_assoc]
    congr 1
    funext y
    exact ih y

theorem wordRun_stop_succ (t : ℕ) :
    wordRun P (t+1) (stop P v) = none := by
  simp [wordRun,wordNext,stop]

theorem wordStop_times_unique {t u : ℕ}
    (h : wordRun P t x = some (stop P v))
    (h' : wordRun P u x = some (stop P v')) : t = u ∧ v = v' := by
  have aux {t u : ℕ} {v v' : Data (2^bits) R} (hle : t ≤ u)
      (h : wordRun P t x = some (stop P v))
      (h' : wordRun P u x = some (stop P v')) : t = u ∧ v = v' := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    subst u
    cases d with
    | zero =>
      have he : stop P v = stop P v' := Option.some.inj (h.symm.trans (by simpa using h'))
      exact ⟨by omega,congrArg Prod.snd he⟩
    | succ d =>
      have he : wordRun P (d+1) (stop P v) = some (stop P v') := by
        simpa only [wordRun_add,h,Option.bind_some] using h'
      rw [wordRun_stop_succ] at he
      contradiction
  rcases le_total t u with hle|hle
  · exact aux hle h h'
  · obtain ⟨he,hv⟩ := aux hle h' h
    exact ⟨he.symm,hv.symm⟩

theorem wordArrayStop_times_unique (hc : code.toList = P) {t u : ℕ}
    (h : wordArrayRun P code hc t x = some (stop P v))
    (h' : wordArrayRun P code hc u x = some (stop P v')) : t = u ∧ v = v' := by
  rw [wordArrayRun_eq hc] at h h'
  exact wordStop_times_unique h h'

theorem wordRuns_stop_unique_of_run (hc : code.toList = P) {t : ℕ}
    (h : run P t x = some (stop P v)) :
    wordRun P t x = some (stop P v) ∧
      wordArrayRun P code hc t x = some (stop P v) ∧
      (∀ u v', wordRun P u x = some (stop P v') → u = t ∧ v' = v) ∧
      (∀ u v', wordArrayRun P code hc u x = some (stop P v') → u = t ∧ v' = v) := by
  have hw := wordRun_of_run h
  have ha := wordArrayRun_of_run hc h
  exact ⟨hw,ha,fun _ _ hu => wordStop_times_unique hu hw,
    fun _ _ hu => wordArrayStop_times_unique hc hu ha⟩

end BSV2.RAM.Machine
