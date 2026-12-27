import BSV2.RAMMainFreqTime

/-! Finite writes above a stated block boundary. The end address can
vary by run. Every actual read and write is still bounded by Runs. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


def Region (n i : ℕ) (m w : Mem) := ∃ r, Keeps (block n i) r m w

namespace Region
variable {m w z : Mem} {n i j k r : ℕ}

theorem refl (n i : ℕ) (m : Mem) : Region n i m m := ⟨0,Keeps.refl _ _ _⟩

theorem of_keeps (h : Keeps k r m w) (hk : block n i ≤ k) : Region n i m w :=
  ⟨k+r,h.subset hk (Nat.le_add_left ..)⟩

theorem block_write (h : Keeps (block n j) r m w) (hj : i≤j) : Region n i m w :=
  of_keeps h (Recovery.block_mono n hj)

theorem lower (h : Region n j m w) (hj : i≤j) : Region n i m w := by
  obtain ⟨_,hk⟩ := h
  exact block_write hk hj

theorem trans (h : Region n i m w) (g : Region n i w z) : Region n i m z := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨r+s,(hr.subset le_rfl (Nat.add_le_add_left (Nat.le_add_right ..) _)).trans
    (hs.subset le_rfl (Nat.add_le_add_left (Nat.le_add_left ..) _))⟩

theorem next (h : Region n i m w) (g : Region n j w z) (hj : i≤j) : Region n i m z :=
  h.trans (g.lower hj)

theorem switch {l a c : ℕ} (h : Switch.Writes k r a c m w)
    (hk : block n l ≤ k) (ha : block n l ≤ a) : Region n l m w := by
  obtain ⟨_,hs,ht⟩ := h
  exact (of_keeps hs hk).trans (of_keeps ht ha)

theorem input {b : ℕ} {F : ℕ → ZMod b} (h : Region n i m w)
    (hf : Prefix.Input m n (block n j) F) (hj : j < i) : Prefix.Input w n (block n j) F := by
  obtain ⟨_,hk⟩ := h
  exact hf.left hk (Recovery.gap_vec n hj)

end Region

end BSV2.RAM.Main.Job
