import BSV2.RAMScaledBasic

/-! Choose the continuation on all legal intermediate states at once. The larger of two fixed exponents bounds both commands. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}
open Finset
variable {L : X → ℕ}

namespace Scaled
open Work

theorem seq (h : Scaled Γ L R P) (hl : ∀ x, 0<L x)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y) (Δ.mem y)) →
      Scaled Δ (fun y => L (f y)) (fun y => S (f y)) (fun y => Q (f y))) :
    Scaled Γ L (fun x => R x + S x) Q := by
  let f := After.x (P:=P)
  let Δ := {Γ.pull f with mem := After.mem}
  have v : Live Γ Δ f := ⟨fun _ => rfl,fun _ => rfl,(Γ.restrict f).slots⟩
  obtain ⟨i,r⟩ := h
  obtain ⟨j,s⟩ := next v After.done
  obtain ⟨c,a,H⟩ := r.uniform
  obtain ⟨d,b,G⟩ := s.uniform
  refine ⟨max i j,.seq c d,_,_,(Γ.words.bound a).max (Γ.words.bound b),
    (Γ.control.bound a).add (Γ.control.bound b),fun x => ?_⟩
  obtain ⟨m,M,hm⟩ := H x
  obtain ⟨w,W,hw⟩ := G ⟨x,m,hm⟩
  refine ⟨w,(Cmd.seq_ok (M.expand (le_max_left _ _))
    (W.expand (le_max_right _ _))).mono ?_,hw⟩
  rw [Nat.mul_add (_+1) (Γ.control x^a)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul
    (Nat.succ_le_succ (Nat.le_add_right ..)) (Nat.pow_le_pow_right (hl x) (le_max_left i j)))))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul
      (Nat.succ_le_succ (Nat.le_add_left ..)) (Nat.pow_le_pow_right (hl x) (le_max_right i j)))))

theorem chain (h : Scaled Γ L R P) (hl : ∀ x, 0<L x)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y) (Δ.mem y)) →
      Scaled Δ (fun y => L (f y)) (fun y => R (f y)) (fun y => Q (f y))) :
    Scaled Γ L R Q :=
  (h.seq (S:=R) hl next).cost (c:=2) (k:=0) fun x => by
    rw [pow_zero,mul_one]; omega

end Scaled

end BSV2.RAM
