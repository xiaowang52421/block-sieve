import BSV2.RAMWork

/-! Sequencing has to supply a single continuation for every possible
intermediate state. Both command trees stay independent of the input. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

namespace Work

structure After (P : X → Mem → Prop) where
  x : X
  mem : Mem
  done : P x mem

theorem seq (h : Work Γ R P)
    (k : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y) (Δ.mem y)) → Work Δ (fun y => S (f y)) (fun y => Q (f y))) :
    Work Γ (fun x => R x + S x) Q := by
  let f := After.x (P:=P)
  let Δ := {Γ.pull f with mem := After.mem}
  have v : Live Γ Δ f := ⟨fun _ => rfl,fun _ => rfl,(Γ.restrict f).slots⟩
  obtain ⟨c,i,H⟩ := h.uniform
  obtain ⟨d,j,G⟩ := (k v After.done).uniform
  refine ⟨.seq c d,_,_,(Γ.words.bound i).max (Γ.words.bound j),
    (Γ.control.bound i).add (Γ.control.bound j),fun x => ?_⟩
  obtain ⟨m,M,hm⟩ := H x
  obtain ⟨w,W,hw⟩ := G ⟨x,m,hm⟩
  refine ⟨w,(Cmd.seq_ok (M.expand (le_max_left _ _))
    (W.expand (le_max_right _ _))).mono ?_,hw⟩
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right ..)))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_left ..)))

theorem chain (h : Work Γ R P)
    (k : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y) (Δ.mem y)) → Work Δ (fun y => R (f y)) (fun y => Q (f y))) :
    Work Γ R Q :=
  (seq (S:=R) h k).cost (.const 2) fun x => by omega

theorem bind (ha : Quick Γ a)
    (k : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      Frozen Δ (fun y => a (f y)) → Work Δ (fun y => R (f y)) (fun y => P (f y))) :
    Work Γ R P :=
  save ha (k (Γ.extend a) (Frozen.reg 0 ha.wide fun _ => rfl))

end Work
end BSV2.RAM
