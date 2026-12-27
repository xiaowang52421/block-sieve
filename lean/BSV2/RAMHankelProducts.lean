import BSV2.RAMHankelStage
import BSV2.RAMHankelCall

/-! Account for staging and all products, including the complete polynomial arena. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}
variable [Fact (1<b)] {ρ : ℕ}

omit [Fact (1<b)] in
theorem Ready.base (h : Ready Γ P cut) (hm : Frozen Γ M) (ha : Frozen Γ a) :
    Frozen Γ (fun x => (P x).base (M x) (a x)) :=
  ha.add ((h.chunk hm).add (h.chunk hm))

theorem products (hr : ρ=2 ∨ ρ=3) (unit : IsUnit (ρ:ZMod b))
    (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x)
    (pl : ∀ x, 0<L x) (pm : ∀ x, 0<M x)
    (pt : ∀ x, 0<(P x).tags) (pw : ∀ x, 0<(P x).span)
    (hz : Frozen Γ src) (hd : ∀ x, Vectors (Γ.mem x) (src x) (D x))
    (he : ∀ x, src x+(P x).inputs*M x ≤ a x) :
    Work Γ (fun x => (P x).chunk (M x)+(P x).chunk (M x)+(P x).bill (M x))
      (fun x w => Keeps (a x) ((P x).workspace (M x)) (Γ.mem x) w ∧
        Vectors w ((P x).base (M x) (a x)) ((P x).products (D x))) := by
  refine (prepare h ha hm hl hs hc hz hd he).seq (S:=fun x => (P x).bill (M x)) ?_
  intro Y Δ f t H
  refine (call hr unit (hl t) ((h.size hm) t) (h.width t) (ha t)
    ((ha.add (h.chunk hm)) t) ((h.base hm ha) t) (t.wide hs)
    (fun _ => pl _) (fun _ => Nat.mul_pos (pt _) (pm _))
    (fun _ => Nat.mul_pos (by decide : 0<2) (pw _))
    (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
    (fun _ => (Nat.add_assoc ..).le) (fun y => (H y).2.1) (fun y => (H y).2.2)).post ?_
  intro y w hw
  exact ⟨(H y).1.adjacent hw.1,hw.2⟩

end BSV2.RAM.Hankel
