import BSV2.MachineMain

/-! Worst-case time is the attained maximum of hardware stopping times. Its definition does not use the higher-level program, its cost function or any chosen upper bound. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b K c n S R : ℕ} {q : Cmd} {xs : List ℕ}

def stoppingTimes (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Set ℕ :=
  {a | ∃ (F G : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded xs w ∧ Inputs n F G (liftMem w.mem) ∧ Stops P w v a}

noncomputable def worst (b K R : ℕ) (P : List Instr) (n : ℕ) :=
  sSup (stoppingTimes b K R P n [n])

theorem Computes.time_le (h : Computes b K R P n xs t)
    (ha : i ∈ stoppingTimes b K R P n xs) : i ≤ t := by
  obtain ⟨F,G,w,v,hl,hi,hs⟩ := ha
  obtain ⟨a,ht,_,_,_,hu⟩ := (h F G).2 w hl hi
  exact (hu _ _ hs).1.le.trans ht

theorem Computes.attained (h : Computes b K R P n xs t) :
    IsGreatest (stoppingTimes b K R P n xs) (sSup (stoppingTimes b K R P n xs)) := by
  have hb : BddAbove (stoppingTimes b K R P n xs) := ⟨t,fun _ ha => h.time_le ha⟩
  have hn : (stoppingTimes b K R P n xs).Nonempty := by
    obtain ⟨w,hw,hi⟩ := (h 0 0).1
    obtain ⟨a,_,v,hv,_⟩ := (h 0 0).2 w hw hi
    exact ⟨a,0,0,w,v,hw,hi,hv⟩
  exact ⟨Nat.sSup_mem hn hb,fun _ ha => le_csSup hb ha⟩

theorem Computes.maximum (h : Computes b K R P n xs t) :
    Computes b K R P n xs (sSup (stoppingTimes b K R P n xs)) := by
  intro F G
  refine ⟨(h F G).1,fun w hl hi => ?_⟩
  obtain ⟨a,_,v,hs,hv⟩ := (h F G).2 w hl hi
  exact ⟨a,h.attained.2 ⟨F,G,w,v,hl,hi,hs⟩,v,hs,hv⟩

variable {T : ℕ → ℕ}

theorem Program.maximum (h : Program b K R P T) :
    Program b K R P (worst b K R P) ∧
    (∀ n, worst b K R P n ∈ stoppingTimes b K R P n [n]) ∧
    (∀ n, worst b K R P n ≤ T n) :=
  ⟨⟨h.1,fun n => (h.2 n).maximum⟩,fun n => (h.2 n).attained.1,
    fun n => (h.2 n).time_le (h.2 n).attained.1⟩

open Filter Asymptotics

theorem Program.worst_cost (h : Program b K R P T) :
    (fun n => (worst b K R P n:ℝ)) =O[atTop] (fun n => (T n:ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [] with n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  exact_mod_cast h.maximum.2.2 n

end BSV2.RAM.Machine
