import BSV2.LunaSectionGenericPrep
import BSV2.LunaRateShear

/-! Compute the width of an unpadded grid and install its bank. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM RAM.Expr
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {N e t B : ℕ}

def genericPrep : Cmd :=
  .save (floorE 0) (.call [.reg 3,.reg 0] U.givenPrep)

theorem genericPrep_ok (s m : Mem) (hN : 0 < N) (hf : 2*(N+2) ≤ B)
    (ht : t+1+U.bankWords (Nat.log 2 N) ≤ B)
    (hw : ceiling (t+1) U.factor (Nat.log 2 N) U.degree ≤ B) :
    ∃ w, Cmd.Runs m (params s t e N) B (U.prepTime (Nat.log 2 N)) w U.genericPrep ∧
      Keeps t (1+U.bankWords (Nat.log 2 N)) m w ∧ (U.plan t (Nat.log 2 N)).ready w := by
  let K := Nat.log 2 N
  let u := params s t e N
  have hK : K ≤ B := by
    have := (room_size U.factor K).2.2
    have hh : t+1+U.bankWords K ≤ B := ht
    unfold bankWords at hh
    omega
  have ht' : t ≤ B := by omega
  have rn := floor_ok m (s:=u) (i:=0) (show u 0 = N from rfl) hN hf
  obtain ⟨w,hc,hk,hr⟩ := U.given_prep_ok (frame (push u K) [t,K]) m ht hw rfl rfl
  have args : Args m (push u K) B 4 [t,K] [.reg 3,.reg 0] :=
    .cons (Expr.slot_ok m 3 (show push u K 3 = t from rfl) ht')
      (.cons (Expr.slot_ok m 0 (show push u K 0 = K from rfl) hK) .nil)
  have call := Cmd.call_ok args hc
  exact ⟨w,(Cmd.save_ok rn call).mono (by unfold prepTime; omega),hk,hr⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear