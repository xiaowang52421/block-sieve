import BSV2.RAMSwitchWrite

/-! Complete change of the packed dimension and its transpose.
Output and source can overlap. Only the tile area must be disjoint. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

def Writes (v r u s : ℕ) (m w : Mem) :=
  ∃ z, Keeps v r m z ∧ Keeps u s z w

theorem Writes.keeps {a k v r u s : ℕ} {m w : Mem} (h : Writes v r u s m w)
    (hv : a≤v) (he : v+r≤a+k) (hu : a≤u) (hf : u+s≤a+k) :
    Keeps a k m w := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact (h₁.subset hv he).trans (h₂.subset hu hf)

def toBands {S : ℕ} (b n : ℕ) (P : Layout S) := turning b n P + bands b n P
def toRows {S : ℕ} (b n : ℕ) (P : Layout S) :=
  turning b n P + count n P (width b n)

namespace Params
variable [NeZero b]

theorem forward (h : Params Γ b n P) (ha : Frozen Γ a) (hu : Frozen Γ u) (hv : Frozen Γ v)
    (hs : ∀ x, Stored (Γ.mem x) (a x) (A x))
    (he : ∀ x, a x+count (n x) (P x) (width b (n x)) ≤ v x)
    (hf : ∀ x, u x+bands b (n x) (P x) ≤ v x) :
    Work Γ (fun x => toBands b (n x) (P x)) (fun x w =>
      Writes (v x) (area b (n x) (P x)) (u x) (bands b (n x) (P x)) (Γ.mem x) w ∧
        Striped w (u x) (A x ∘ site (P:=P x) (h.pos x))) := by
  apply Work.seq (S:=fun x => bands b (n x) (P x)) (h.rowsToTiles ha hv hs he)
  intro Y Δ f p H
  have t := (h.scope p).writeBands (hu.scope p) (hv.scope p) (fun y => (H y).2)
    (fun _ => hf _)
  exact t.post fun y _ hw => ⟨⟨_,(H y).1,hw.1⟩,hw.2⟩

theorem backward (h : Params Γ b n P) (ha : Frozen Γ a) (hu : Frozen Γ u) (hv : Frozen Γ v)
    (hs : ∀ x, Striped (Γ.mem x) (a x) (F x))
    (he : ∀ x, a x+bands b (n x) (P x) ≤ v x)
    (hf : ∀ x, u x+count (n x) (P x) (width b (n x)) ≤ v x) :
    Work Γ (fun x => toRows b (n x) (P x)) (fun x w =>
      Writes (v x) (area b (n x) (P x)) (u x) (count (n x) (P x) (width b (n x))) (Γ.mem x) w ∧
        Stored (P:=P x) w (u x) (deposit (site (h.pos x)) (F x))) := by
  apply Work.seq (S:=fun x => count (n x) (P x) (width b (n x))) (h.bandsToTiles ha hv hs he)
  intro Y Δ f p H
  have t := (h.scope p).writeRows (hu.scope p) (hv.scope p) (fun y => (H y).2)
    (fun _ => hf _)
  exact t.post fun y _ hw => ⟨⟨_,(H y).1,hw.1⟩,hw.2⟩

end Params
end BSV2.RAM.Switch
