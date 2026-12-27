import BSV2.RAMHankelProducts
import BSV2.RAMHankelCombine
import BSV2.RAMHankelFormula

/-! One program, with two explicit write regions and all three phases charged. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}
variable [Fact (1<b)] {ρ : ℕ}

theorem run (hr : ρ=2 ∨ ρ=3) (unit : IsUnit (ρ:ZMod b))
    (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x)
    (pl : ∀ x, 0<L x) (pm : ∀ x, 0<M x)
    (pt : ∀ x, 0<(P x).tags) (pw : ∀ x, 0<(P x).span)
    (hz : Frozen Γ src) (hd : ∀ x, Vectors (Γ.mem x) (src x) (D x))
    (he : ∀ x, src x+(P x).inputs*M x ≤ a x)
    (hw : Frozen Γ dst) (hw₁ : ∀ x, cut x≤dst x) (hw₂ : ∀ x, dst x+(P x).outputs*M x ≤ a x) :
    Work Γ (fun x => (P x).fee (M x))
      (fun x w => (∃ v, Keeps (a x) ((P x).workspace (M x)) (Γ.mem x) v ∧
                         Keeps (dst x) ((P x).outputs*M x) v w) ∧
        Vectors w (dst x) ((P x).act (D x))) := by
  refine (products hr unit h ha hm hl hs hc pl pm pt pw hz hd he).seq
    (S:=fun x => (P x).outputs*M x*((P x).terms+1)) ?_
  intro Y Δ f t H
  have h' := h.scope t (fun y i hi => (H y).1 _ (.inl (hi.trans_le (hc _))))
  refine (combine h' (hw.scope t) (hm.scope t) (hl.scope t) (t.wide hs)
    (fun _ => hw₁ _) ((h.base hm ha).scope t)
    (fun y => (H y).2) (fun y => (hw₂ _).trans (Nat.le_add_right ..))).post ?_
  intro y w hg
  exact ⟨⟨_,(H y).1,hg.1⟩,hg.2⟩

end BSV2.RAM.Hankel
