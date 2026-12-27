import BSV2.MachineWord

/-! Determinism and uniqueness of the first halted state and its exact time. -/
namespace BSV2.RAM.Machine
variable {M R : ℕ} {P : List Instr} {w v v' : Data M R}

theorem next_deterministic {x y z : State P M R}
    (h : next P x = some y) (h' : next P x = some z) : y = z :=
  Option.some.inj (h.symm.trans h')

theorem run_deterministic {t : ℕ} {x y z : State P M R}
    (h : run P t x = some y) (h' : run P t x = some z) : y = z :=
  Option.some.inj (h.symm.trans h')

theorem run_add (t u : ℕ) (x : State P M R) :
    run P (t+u) x = (run P t x).bind (run P u) := by
  induction t generalizing x with
  | zero => simp only [Nat.zero_add,run,Option.bind_some]
  | succ t ih =>
    rw [Nat.succ_add]
    simp only [run,Option.bind_assoc]
    congr 1
    funext y
    exact ih y

theorem run_stop_succ (t : ℕ) :
    run P (t+1) (stop P v) = none := by
  simp [run,next,stop]

theorem stop_times_unique {t u : ℕ}
    (h : run P t (start P w) = some (stop P v))
    (h' : run P u (start P w) = some (stop P v')) : t = u ∧ v = v' := by
  have aux {t u : ℕ} {v v' : Data M R} (hle : t ≤ u)
      (h : run P t (start P w) = some (stop P v))
      (h' : run P u (start P w) = some (stop P v')) : t = u ∧ v = v' := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    subst u
    cases d with
    | zero =>
      have he : stop P v = stop P v' := Option.some.inj (h.symm.trans (by simpa using h'))
      exact ⟨by omega,congrArg Prod.snd he⟩
    | succ d =>
      have he : run P (d+1) (stop P v) = some (stop P v') := by
        simpa only [run_add,h,Option.bind_some] using h'
      rw [run_stop_succ] at he
      contradiction
  rcases le_total t u with hle|hle
  · exact aux hle h h'
  · obtain ⟨he,hv⟩ := aux hle h' h
    exact ⟨he.symm,hv.symm⟩

theorem halts_unique {T T' : ℕ} (h : Halts P T w v) (h' : Halts P T' w v') :
    v = v' := by
  obtain ⟨t,_,ht⟩ := h
  obtain ⟨u,_,hu⟩ := h'
  exact (stop_times_unique ht hu).2

theorem halts_exact_unique {T T' : ℕ} (h : Halts P T w v) (h' : Halts P T' w v') :
    ∃ t, t ≤ T ∧ t ≤ T' ∧ run P t (start P w) = some (stop P v) ∧
      ∀ u v'', run P u (start P w) = some (stop P v'') → u = t ∧ v'' = v := by
  obtain ⟨t,ht,hr⟩ := h
  obtain ⟨u,hu,hs⟩ := h'
  have he := (stop_times_unique hr hs).1
  refine ⟨t,ht,?_,hr,fun i v'' hi => stop_times_unique hi hr⟩
  simpa only [he] using hu

end BSV2.RAM.Machine


