import BSV2.GenScope
import BSV2.RAMInvariant

/-! A uniform program with a separately charged number of visits.
Each visit can use polynomial control time. A control base of two
specializes the rule to an absolute constant per visit. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

def Work (Γ : Frame X) (R : X → ℕ) (P : X → Mem → Prop) :=
  ∃ (c : Cmd) (B K : X → ℕ), Wide Γ B ∧ Short Γ K ∧
    ∀ x, ∃ w, Cmd.Runs (Γ.mem x) (Γ.regs x) (B x) ((R x+1)*K x) w c ∧ P x w

namespace Work

theorem uniform (h : Work Γ R P) :
    ∃ (c : Cmd) (d : ℕ), ∀ x,
      ∃ w, Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^d) ((R x+1)*Γ.control x^d) w c ∧
        P x w := by
  obtain ⟨c,_,_,⟨i,hB⟩,⟨j,hK⟩,H⟩ := h
  refine ⟨c,max i j,fun x => ?_⟩
  obtain ⟨w,W,hw⟩ := H x
  exact ⟨w,(W.expand ((hB x).trans (Γ.words.mono x (le_max_left _ _)))).mono
    (Nat.mul_le_mul_left _ ((hK x).trans (Γ.control.mono x (le_max_right _ _)))),hw⟩

theorem post (h : Work Γ R P) (e : ∀ x w, P x w → Q x w) : Work Γ R Q := by
  obtain ⟨c,B,K,hB,hK,H⟩ := h
  refine ⟨c,B,K,hB,hK,fun x => ?_⟩
  obtain ⟨w,W,hw⟩ := H x
  exact ⟨w,W,e x w hw⟩

theorem cost {u : X → ℕ} (h : Work Γ R P) (hu : Short Γ u)
    (e : ∀ x, R x+1 ≤ (S x+1)*u x) : Work Γ S P := by
  obtain ⟨c,B,K,hB,hK,H⟩ := h
  refine ⟨c,B,_,hB,hu.mul hK,fun x => ?_⟩
  obtain ⟨w,W,hw⟩ := H x
  exact ⟨w,W.mono ((Nat.mul_le_mul_right _ (e x)).trans_eq (mul_assoc ..)),hw⟩

theorem mono (h : Work Γ R P) (e : ∀ x, R x ≤ S x) : Work Γ S P :=
  h.cost (.const 1) (fun x => by rw [mul_one]; exact Nat.succ_le_succ (e x))

theorem store (ha : Quick Γ a) (hb : Quick Γ b)
    (h : ∀ x, P x (write (Γ.mem x) (a x) (b x))) : Work Γ (fun _ => 0) P := by
  obtain ⟨e,B,T,hB,hT,H⟩ := ha.realize
  obtain ⟨d,C,U,hC,hU,G⟩ := hb.realize
  refine ⟨.store e d,_,_,hB.max hC,hT.add (hU.add (.const 1)),fun x => ?_⟩
  simp only [zero_add,one_mul]
  exact ⟨_,Cmd.store_ok ((H x).expand (le_max_left _ _))
    ((G x).expand (le_max_right _ _)),h x⟩

theorem save (ha : Quick Γ a) (h : Work (Γ.push a) R P) : Work Γ R P := by
  obtain ⟨e,B,T,hB,hT,H⟩ := ha.realize
  obtain ⟨c,C,K,hC,hK,G⟩ := h
  refine ⟨.save e c,_,_,hB.max hC,(hT.add (.const 1)).add hK,fun x => ?_⟩
  obtain ⟨w,W,hw⟩ := G x
  refine ⟨w,(Cmd.save_ok ((H x).expand (le_max_left _ _))
    (W.expand (le_max_right _ _))).mono ?_,hw⟩
  rw [mul_add,← add_assoc]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

end Work
end BSV2.RAM
