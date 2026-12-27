import BSV2.LunaReachShearStep

namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Tensor Expr
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {t K k B : ℕ} {s m w : Mem}

theorem scratch_le (hk : k ≤ K) :
    address t U.factor K k + steps U.factor k U.degree ≤ t + U.bankWords K := by
  have hi := (interval t U.factor hk).2
  have ha : address t U.factor K k ≤ t + size U.factor K := (Nat.le_add_right ..).trans hi
  have hs := U.steps_mono hk
  unfold bankWords
  omega

theorem fill_ok (s m : Mem) (hb : t+U.bankWords K ≤ B)
    (hw : ceiling t U.factor K U.degree ≤ B) :
    ∃ w, Cmd.Runs m (inputs s t U.factor K U.tag) B (duration U.factor K U.degree) w U.fill ∧
      Keeps t (U.bankWords K) m w ∧ U.Pages t K w := by
  let I := fun i w => Keeps t (U.bankWords K) m w ∧ ∀ k < i, U.Present t K k w
  have hs : t + size U.factor K ≤ B := by unfold bankWords at hb; omega
  have h := (room_size U.factor K).2.2
  have rk := RAM.Expr.slot_ok (s:=inputs s t U.factor K U.tag) m 1 (x:=K) rfl (show K ≤ B by omega)
  have r := RAM.Expr.add_ok rk (RAM.Expr.lit_ok m _ (show 1 ≤ B by omega)) (by omega)
  have hz : I 0 m := ⟨Keeps.refl _ _ _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨w,hc,he,hf⟩ := Cmd.repeat_const (u:=steps U.factor K U.degree+38) (c:=U.step) r I hz
    (fun i hi u hu => by
      have hi' := Nat.le_of_lt_succ hi
      obtain ⟨v',h₁,h₂,h₃⟩ := U.step_ok s u hi' hb hw
      have h₄ := (interval t U.factor hi').1
      refine ⟨v',h₁,hu.1.trans (h₂.subset h₄ (U.scratch_le hi')),?_⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|rfl
      · exact (hu.2 k h').left h₂ (earlier t U.factor h' hi')
      · exact h₃)
  exact ⟨w,hc.mono (le_of_eq (by unfold duration; ring)),he,fun k hk => hf k (Nat.lt_succ_of_le hk)⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear


