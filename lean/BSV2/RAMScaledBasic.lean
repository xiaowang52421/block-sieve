import BSV2.RAMWorkLoop
import BSV2.RAMWorkGuard

/-! A coarse visit may use a fixed power of a given scale. The scale is a cost factor only, with no enlargement of the word width. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}
open Finset
variable {L : X → ℕ}

def Scaled (Γ : Frame X) (L R : X → ℕ) (P : X → Mem → Prop) :=
  ∃ k : ℕ, Work Γ (fun x => (R x+1)*L x^k) P

namespace Scaled

theorem lift (L : X → ℕ) (h : Work Γ R P) : Scaled Γ L R P :=
  ⟨0,h.mono fun _ => by rw [pow_zero,mul_one];exact Nat.le_succ _⟩

theorem post (h : Scaled Γ L R P) (e : ∀ x w, P x w → Q x w) : Scaled Γ L R Q := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.post e⟩

theorem cost {k c : ℕ} (h : Scaled Γ L R P)
    (he : ∀ x, R x+1 ≤ c*((S x+1)*L x^k)) : Scaled Γ L S P := by
  obtain ⟨j,h⟩ := h
  refine ⟨k+j,h.cost (.const (c+1)) ?_⟩
  intro x
  have q := Nat.mul_le_mul_right (L x^j) (he x)
  rw [Nat.mul_assoc c, Nat.mul_assoc (S x+1),← pow_add] at q
  rw [Nat.mul_comm _ (c+1),Nat.add_mul c 1,Nat.mul_add c,one_mul]
  omega

theorem mono (h : Scaled Γ L R P) (he : ∀ x, R x ≤ S x) : Scaled Γ L S P :=
  h.cost (c:=1) (k:=0) fun x => by
    rw [one_mul,pow_zero,mul_one]
    exact Nat.succ_le_succ (he x)

theorem bind (ha : Quick Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      Frozen Δ (fun y => a (f y)) →
      Scaled Δ (fun y => L (f y)) (fun y => R (f y)) (fun y => P (f y))) :
    Scaled Γ L R P := by
  obtain ⟨k,h⟩ := next (Γ.extend a) (Frozen.reg 0 ha.wide fun _ => rfl)
  exact ⟨k,Work.save ha h⟩

theorem guard {A : X → Prop} (test : Test Γ A)
    (yes : Scaled (Γ.pull (Subtype.val (p:=A))) (fun y => L y.val)
      (fun y => R y.val) (fun y => P y.val))
    (no : ∀ x, ¬ A x → P x (Γ.mem x)) : Scaled Γ L R P := by
  obtain ⟨k,h⟩ := yes
  exact ⟨k,Work.guard test h no⟩

end Scaled

end BSV2.RAM
