import BSV2.RAMWorkSeq
import BSV2.AppendixQuickLogic

/-! Real conditional commands with different visit budgets, charged only on the taken branch. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
open Appendix.Gen (bit_yes bit_no)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

namespace Work

theorem skip (h : ∀ x, P x (Γ.mem x)) : Work Γ R P :=
  ⟨.skip,_,_,.const 0,.const 1,fun x =>
    ⟨_,(show Cmd.Runs (Γ.mem x) (Γ.regs x) 0 1 (Γ.mem x) .skip from
      Trace.good_pay _ (Nat.zero_le _) _).mono (by simp),h x⟩⟩

theorem branch {A : X → Prop} (test : Test Γ A)
    (yes : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      (∀ y, A (f y)) → Work Δ (fun y => R (f y)) (fun y => P (f y)))
    (no : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      (∀ y, ¬ A (f y)) → Work Δ (fun y => R (f y)) (fun y => P (f y))) :
    Work Γ R P := by
  obtain ⟨u,B,T,hB,hT,hu⟩ := Quick.realize test
  obtain ⟨v,i,hv⟩ := (yes (Γ.restrict (Subtype.val (p:=A))) (fun y => y.property)).uniform
  obtain ⟨w,j,hw⟩ := (no (Γ.restrict (Subtype.val (p:=fun x => ¬ A x))) (fun y => y.property)).uniform
  refine ⟨.branch u v w,_,_,hB.max (Γ.words.bound (max i j)),
    (hT.add (.const 1)).add (Γ.control.bound (max i j)),fun x => ?_⟩
  have e := (hu x).expand (le_max_left (B x) (Γ.words x^max i j))
  dsimp only at e
  have k : T x + (1 + (R x+1)*Γ.control x^max i j) ≤
      (R x+1)*((T x+1)+Γ.control x^max i j) := by
    rw [mul_add,← add_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  by_cases h : A x
  · obtain ⟨m,r,p⟩ := hv ⟨x,h⟩
    refine ⟨m,(Cmd.yes_ok e (by rw [bit_yes h];decide) ?_ _).mono k,p⟩
    exact (r.expand ((Γ.words.mono x (le_max_left i j)).trans (le_max_right _ _))).mono
      (Nat.mul_le_mul_left _ (Γ.control.mono x (le_max_left i j)))
  obtain ⟨m,r,p⟩ := hw ⟨x,h⟩
  rw [bit_no h] at e
  refine ⟨m,(Cmd.no_ok e _ ?_).mono k,p⟩
  exact (r.expand ((Γ.words.mono x (le_max_right i j)).trans (le_max_right _ _))).mono
    (Nat.mul_le_mul_left _ (Γ.control.mono x (le_max_right i j)))

end Work

end BSV2.RAM
