import BSV2.LunaSectionMachineWordUnique

namespace BSV2.RAM.Machine

variable {bits R : ℕ} {P : List Instr}

theorem wordArrayRun_toArray_eq (t : ℕ) (x : State P (2^bits) R) :
    wordArrayRun P P.toArray (by simp) t x = wordRun P t x :=
  wordArrayRun_eq (by simp) t x

theorem wordArrayRun_toArray_stop_unique {x : State P (2^bits) R}
    {t : ℕ} {v : Data (2^bits) R} (h : run P t x = some (stop P v)) :
    wordRun P t x = some (stop P v) ∧
      wordArrayRun P P.toArray (by simp) t x = some (stop P v) ∧
      (∀ u v', wordRun P u x = some (stop P v') → u = t ∧ v' = v) ∧
      (∀ u v', wordArrayRun P P.toArray (by simp) u x = some (stop P v') → u = t ∧ v' = v) :=
  wordRuns_stop_unique_of_run (by simp) h

end BSV2.RAM.Machine
