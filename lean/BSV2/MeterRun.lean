import BSV2.MeterNext

/-! Accumulated primitive work along the unique path through the instruction array. The bound holds for every initial state, including errors. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

variable {w u v : WordState P bits R}

theorem meteredRun_spec (P : List Instr) (a : ℕ) (w : WordState P bits R) :
    (wordArrayRun P P.toArray (by simp) a w = none ∧ meteredRun P a w = none) ∨
    ∃ v c, wordArrayRun P P.toArray (by simp) a w = some v ∧
      meteredRun P a w = some (v,c) ∧ a ≤ c ∧ c ≤ 4*a := by
  induction a generalizing w with
  | zero => exact Or.inr ⟨w,0,rfl,rfl,le_rfl,le_rfl⟩
  | succ a ih =>
    rw [wordArrayRun,meteredRun]
    rcases meteredNext_spec w with ⟨h,g⟩ | ⟨u,c,h,g,hc,hd⟩
    · rw [h,g]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [h,g]
      simp only [Option.bind_eq_bind,Option.bind_some]
      rcases ih u with ⟨h',g'⟩ | ⟨v,d,h',g',hl,hu⟩
      · rw [h',g']
        exact Or.inl ⟨rfl,rfl⟩
      · rw [h',g']
        exact Or.inr ⟨v,c+d,rfl,rfl,by omega,by omega⟩

def Measured (P : List Instr) (w v : Data (2^bits) R) (a c : ℕ) :=
  meteredRun P a (start P w) = some (stop P v,c)

variable {x y z : Data (2^bits) R} {c d : ℕ}

theorem Stops.measured (h : Stops P x y a) : ∃ c, Measured P x y a c ∧ a ≤ c ∧ c ≤ 4*a := by
  unfold Stops at h
  rcases meteredRun_spec P a (start P x) with ⟨h',_⟩ | ⟨v,c,h',g,hl,hu⟩
  · rw [h] at h'
    contradiction
  · rw [h] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨c,g,hl,hu⟩

theorem Measured.stops (h : Measured P x y a c) : Stops P x y a ∧ a ≤ c ∧ c ≤ 4*a := by
  unfold Measured at h
  rcases meteredRun_spec P a (start P x) with ⟨_,g⟩ | ⟨v,d,h',g,hl,hu⟩
  · rw [h] at g
    contradiction
  · rw [h] at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
    exact ⟨h',hl,hu⟩

theorem Measured.unique (h : Measured P x y a c) (h' : Measured P x z t d) :
    t=a ∧ z=y ∧ d=c := by
  obtain ⟨rfl,rfl⟩ := wordArrayStop_times_unique (by simp : P.toArray.toList = P)
    h'.stops.1 h.stops.1
  exact ⟨rfl,rfl,(Prod.mk.inj (Option.some.inj (h'.symm.trans h))).2⟩

end BSV2.RAM.Machine
