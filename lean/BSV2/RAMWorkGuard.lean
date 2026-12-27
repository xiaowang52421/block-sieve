import BSV2.RAMWorkBranch

/-! Restriction to a true guard followed by a genuine no-op on its complement. The ambient memory is unchanged by the test. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

theorem Work.guard {A : X → Prop} (test : Test Γ A)
    (yes : Work (Γ.pull (Subtype.val (p:=A))) (fun y => R y.val) (fun y => P y.val))
    (no : ∀ x, ¬ A x → P x (Γ.mem x)) : Work Γ R P := by
  obtain ⟨u,B,T,hB,hT,hu⟩ := Quick.realize test
  obtain ⟨c,j,hc⟩ := yes.uniform
  refine ⟨.branch u c .skip,_,_,hB.max (Γ.words.bound j),
    (hT.add (.const 1)).add (Γ.control.bound j),fun x => ?_⟩
  have e := (hu x).expand (le_max_left (B x) (Γ.words x^j))
  dsimp only at e
  have k : T x + (1 + (R x+1)*Γ.control x^j) ≤
      (R x+1)*((T x+1)+Γ.control x^j) := by
    rw [mul_add,← add_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  by_cases h : A x
  · obtain ⟨m,r,p⟩ := hc ⟨x,h⟩
    exact ⟨m,(Cmd.yes_ok e (by rw [Appendix.Gen.bit_yes h];decide)
      (r.expand (le_max_right _ _)) _).mono k,p⟩
  rw [Appendix.Gen.bit_no h] at e
  have base : Cmd.Runs (Γ.mem x) (Γ.regs x) (max (B x) (Γ.words x^j)) 1 (Γ.mem x) .skip :=
    Trace.good_pay _ (Nat.zero_le _) _
  have pos := Γ.control.mono x (Nat.zero_le j)
  rw [pow_zero] at pos
  exact ⟨_,(Cmd.no_ok e _ (base.mono (pos.trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))).mono k,no x h⟩

end BSV2.RAM
