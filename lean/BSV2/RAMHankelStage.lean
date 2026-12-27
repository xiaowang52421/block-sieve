import BSV2.RAMHankelPrepare

/-! Stage both arrays in adjacent disjoint regions and retain the first while writing the second. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}
variable [NeZero b]

namespace Plan
variable (R : Plan b)
def chunk (m : ℕ) := R.size m*R.width
def offset (m a : ℕ) := a + R.chunk m
def base (m a : ℕ) := a + (R.chunk m + R.chunk m)
def arena (m : ℕ) := Appendix.Product.storage (R.size m) R.width
def workspace (m : ℕ) := R.chunk m + R.chunk m + R.arena m
def bill (m : ℕ) := R.size m*(Appendix.Product.Machine.coefficient b*R.width*(ShortCost.bits R.width)^32)
def fee (m : ℕ) := R.chunk m + R.chunk m + R.bill m + R.outputs*m*(R.terms+1)
end Plan

omit [NeZero b] in
theorem Ready.chunk (h : Ready Γ P cut) (hm : Frozen Γ M) :
    Frozen Γ (fun x => (P x).chunk (M x)) :=
  (h.size hm).mul h.width

theorem prepare (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x)
    (hz : Frozen Γ src) (hd : ∀ x, Vectors (Γ.mem x) (src x) (D x))
    (he : ∀ x, src x+(P x).inputs*M x ≤ a x) :
    Work Γ (fun x => (P x).chunk (M x)+(P x).chunk (M x))
      (fun x w => Keeps (a x) ((P x).chunk (M x)+(P x).chunk (M x)) (Γ.mem x) w ∧
        Vectors w (a x) ((P x).first (D x)) ∧
        Vectors w ((P x).offset (M x) (a x)) ((P x).second (L x) (M x))) := by
  refine (first h ha hm hl hs hc hz hd he).seq (S:=fun x => (P x).chunk (M x)) ?_
  intro Y Δ f t H
  have h' := h.scope t (fun y i hi => (H y).1 _ (.inl (hi.trans_le (hc _))))
  refine (second h' ((ha.add (h.chunk hm)).scope t) (hm.scope t) (hl.scope t)
    (t.wide hs) (fun y => (hc _).trans (Nat.le_add_right ..))).post ?_
  intro y w hw
  exact ⟨(H y).1.adjacent hw.1,read_below (H y).2 hw.1 le_rfl,hw.2⟩

end BSV2.RAM.Hankel
