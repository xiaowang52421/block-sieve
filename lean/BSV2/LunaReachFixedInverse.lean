import BSV2.LunaReachFixedFrame

/-! Run the reciprocal program in the scratch area immediately above the input. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen BSV2.Appendix.Gen.Emit RAM RAM.Expr
open BSV2.Appendix.Product.Machine
noncomputable section

theorem inverse_task (b : ℕ) [NeZero b] [Nontrivial (ZMod b)] :
    Task (domain b) (fun _ => 1) (fun j m => Keeps j.U (2*j.U) j.mem m ∧
      Machine.Raw m (2*j.U) (Poly.part j.U (Poly.reciprocal j.F))) := by
  let B : Job b → ℕ := fun j => 3*j.U+(b*b+2*b)
  let T : Job b → ℕ := fun j => 8+padInverseTime j.U
  have hu : Short (domain b) (fun j => j.U) :=
    (Bound.identity (domain b).control).mono (fun j => by
      change j.U ≤ j.U+2
      omega)
  have hB : Wide (domain b) B := by
    have h : Wide (domain b) (fun j => j.U) := hu
    exact ((Bound.const 3).mul h).add (.const _)
  have hT : Short (domain b) T := by
    refine ((Bound.const 8).add ((Bound.const 50).mul ((hu.add (.const 1)).raised 2))).mono ?_
    intro j
    exact Nat.add_le_add_left (padInverseTime_bound j.U) _
  refine ⟨.call [reg 0,reg 1,lit 0,reg 0] (padInverse b),B,T,hB,
    Budget.short hT (fun _ => le_rfl),fun j => ?_⟩
  let s := (domain b).regs j
  have hmod : ModFits b (B j) := by unfold ModFits; dsimp only [B]; omega
  have hj : j.U ≤ B j := by dsimp only [B]; omega
  have hd := j.lt.le.trans hj
  obtain ⟨w,hw,hk,hr⟩ := padInverse_ok s hmod j.monic rfl j.lt.le
    (domain_input j) (show 0+j.F.natDegree ≤ j.U by have := j.lt;omega)
    (show j.U+2*j.U ≤ B j by dsimp only [B]; omega)
  have hu' := slot_ok j.mem 0 (s:=s) (x:=j.U) rfl hj
  have hd' := slot_ok j.mem 1 (s:=s) (x:=j.F.natDegree) rfl hd
  have hz := lit_ok j.mem s (show 0 ≤ B j from Nat.zero_le _)
  have args : Args j.mem s (B j) 8 [j.U,j.F.natDegree,0,j.U]
      [reg 0,reg 1,lit 0,reg 0] := .cons hu' (.cons hd' (.cons hz (.cons hu' .nil)))
  refine ⟨w,Cmd.call_ok args hw,hk,?_⟩
  simpa only [two_mul] using hr

end
end BSV2.Appendix.Product.Tape.Fixed
