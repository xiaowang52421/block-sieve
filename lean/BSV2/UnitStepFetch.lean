import BSV2.UnitStepOperands

/-! A successful fetch identifies a fixed array entry and a legal continuation. There is no reference to a source program in this decomposition. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {w u : WordState P bits R}

theorem fetch (h : meteredNext P w = some (u,c)) :
    ∃ i j v, P.toArray[w.1.val]? = some i ∧
      meteredAct w.1.val w.2 i = some ((j,v),c) ∧
      advance P j v = some (enter u) := by
  unfold meteredNext at h
  cases hf : P.toArray[w.1.val]? with
  | none => simp [hf] at h
  | some i =>
    cases hm : meteredAct w.1.val w.2 i with
    | none => simp [hf,hm] at h
    | some r =>
      obtain ⟨⟨j,v⟩,d⟩ := r
      simp only [hf,hm,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      next hj =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨i,j,v,rfl,hm,?_⟩
        rw [advance,dite_eq_left (show j ≤ P.length by simpa using hj)]
      next => contradiction

theorem unroll (h : meteredRun P (a+1) w = some (u,c)) :
    ∃ v d t, meteredNext P w = some (v,d) ∧ meteredRun P a v = some (u,t) ∧ c=d+t := by
  rw [meteredRun] at h
  cases h₁ : meteredNext P w with
  | none => simp [h₁] at h
  | some r =>
    obtain ⟨v,d⟩ := r
    cases h₂ : meteredRun P a v with
    | none => simp [h₁,h₂] at h
    | some r =>
      obtain ⟨z,t⟩ := r
      simp only [h₁,h₂,Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨v,d,t,rfl,h₂,rfl⟩

end BSV2.RAM.Machine.UnitStep
