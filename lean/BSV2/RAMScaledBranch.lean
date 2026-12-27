import BSV2.RAMScaledBasic

/-! Construct both commands on their exact subdomains and take a single uniform exponent for the actual conditional. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}
open Finset
variable {L : X → ℕ}

open Appendix.Gen (bit_yes bit_no)
theorem Work.splitOn {A : X → Prop} (test : Test Γ A)
    (yes : Work (Γ.pull (Subtype.val (p:=A))) (fun y => R y.val) (fun y => P y.val))
    (no : Work (Γ.pull (Subtype.val (p:=fun x => ¬ A x))) (fun y => R y.val) (fun y => P y.val)) :
    Work Γ R P := by
  obtain ⟨u,B,T,hB,hT,hu⟩ := Quick.realize test
  obtain ⟨v,i,hv⟩ := yes.uniform
  obtain ⟨w,j,hw⟩ := no.uniform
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

theorem Scaled.branch {A : X → Prop} (test : Test Γ A) (pos : ∀ x, 0 < L x)
    (yes : Scaled (Γ.pull (Subtype.val (p:=A))) (fun y => L y.val)
      (fun y => R y.val) (fun y => P y.val))
    (no : Scaled (Γ.pull (Subtype.val (p:=fun x => ¬ A x))) (fun y => L y.val)
      (fun y => R y.val) (fun y => P y.val)) :
    Scaled Γ L R P := by
  obtain ⟨i,h⟩ := yes
  obtain ⟨j,k⟩ := no
  refine ⟨max i j,Work.splitOn test (h.mono ?_) (k.mono ?_)⟩
  · exact fun x => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pos x.val) (le_max_left i j))
  exact fun x => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pos x.val) (le_max_right i j))

end BSV2.RAM
