import BSV2.RAMVanderBank

/-! Remainder and quotient routing and constant-time coefficient reads for both orientations. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

variable {X : Type} {Γ : Frame X} {k s u a cut : X → ℕ} [NeZero b]
  {E : X → Type} [∀ x, CommRing (E x)] [∀ x, Algebra (ZMod b) (E x)]
  {B : ∀ x, PowerVec (ZMod b) (E x) (u x)} {t : ∀ x, E x}

theorem prepare_forward (h : ∀ x, k x≤s x)
    (hk : Frozen Γ k) (hs : Frozen Γ s) (hu : Frozen Γ u) (ha : Frozen Γ a)
    (he : ∀ x, edge (u x) (s x) (a x)≤cut x)
    (hw : ∀ x, bank (B x) (t x) (s x) (a x) (Γ.mem x)) :
    Ready Γ (fun x => forward (B x) (t x) (h x)) cut := by
  have hwid : Frozen Γ (fun x => 2*s x) := fun _ _ _ p => (Quick.const 2).mul (hs p)
  have h₂ := hu.mul hu
  have h₃ := hu.mul h₂
  have hL := h₃.mul hwid
  have h₁ x : a x+length (u x) (s x) ≤ cut x :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (he x)
  have h₄ x : a x+length (u x) (s x)+length (u x) (s x) ≤ cut x :=
    (Nat.le_add_right ..).trans (he x)
  refine ⟨hk,hs.mul hu,h₃,h₂,hs,hk,fun _ _ _ _ _ _ _ q => q,?_,?_,?_,?_,?_⟩
  · intro Y Δ f p i r ci cr
    exact (((ci.splitDigit (i:=i) (hu p)).2).mul (h₂ p)).add cr
  · intro Y Δ f p i ci
    exact (ci.splitDigit (i:=i) (hu p)).1
  · exact fast_read _ ha hwid h₁ fun x => (hw x).1
  · exact fast_read _ (ha.add hL) hwid h₄ fun x => (hw x).2.1
  exact fast_read _ ((ha.add hL).add hL) hwid he fun x => (hw x).2.2

theorem prepare_backward (h : ∀ x, k x≤s x)
    (hk : Frozen Γ k) (hs : Frozen Γ s) (hu : Frozen Γ u) (ha : Frozen Γ a)
    (he : ∀ x, edge (u x) (s x) (a x)≤cut x)
    (hw : ∀ x, bank (B x) (t x) (s x) (a x) (Γ.mem x)) :
    Ready Γ (fun x => backward (B x) (t x) (h x)) cut := by
  have hwid : Frozen Γ (fun x => 2*s x) := fun _ _ _ p => (Quick.const 2).mul (hs p)
  have h₂ := hu.mul hu
  have h₃ := hu.mul h₂
  have hL := h₃.mul hwid
  have h₁ x : a x+length (u x) (s x) ≤ cut x :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (he x)
  have h₄ x : a x+length (u x) (s x)+length (u x) (s x) ≤ cut x :=
    (Nat.le_add_right ..).trans (he x)
  refine ⟨hs.mul hu,hk,h₃,h₃,hs,hs,?_,fun _ _ _ _ _ _ _ q => q,fun _ _ _ _ _ q => q,?_,?_,?_⟩
  · intro Y Δ f p r j cr cj
    exact (cj.mul (hu p)).add (cr.splitDigit (i:=r) (h₂ p)).1
  · exact fast_read _ ((ha.add hL).add hL) hwid he fun x => (hw x).2.2
  · exact fast_read _ (ha.add hL) hwid h₄ fun x => (hw x).2.1
  exact fast_read _ ha hwid h₁ fun x => (hw x).1

end BSV2.RAM.Hankel
