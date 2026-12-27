import BSV2.RAMLongStorage

/-! A layer may change its own row interval and reuse scratch above
block 13. Keep this property stable through repeated subprogram calls. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {m u w : Mem} {i j k a r : ℕ}

def Touch (x : Job p d b) (i j : ℕ) (m w : Mem) :=
  ∀ z, z<block x.n 13 → (z<x.layerBase i j ∨ x.layerBase i j+x.layerSize ≤ z) →
    w z=m z

namespace Touch

theorem refl (x : Job p d b) (i j : ℕ) (m : Mem) : x.Touch i j m m := fun _ _ _ => rfl

theorem trans (h : x.Touch i j m u) (g : x.Touch i j u w) : x.Touch i j m w :=
  fun z hz ha => (g z hz ha).trans (h z hz ha)

theorem scratch (h : Region x.n 13 m w) : x.Touch i j m w := by
  obtain ⟨_,h⟩ := h
  exact fun z hz _ => h z (Or.inl hz)

theorem output (h : Keeps (x.layerBase i j) x.layerSize m w) : x.Touch i j m w :=
  fun z _ hz => h z hz

theorem before (h : x.Touch i j m w) (hi : i<13) :
    ∀ z, z<block x.n i → w z=m z :=
  fun z hz => h z (hz.trans_le (Recovery.block_mono _ hi.le))
    (Or.inl (hz.trans_le (Nat.le_add_right ..)))

theorem retain {A : x.StripeRow} (h : x.Touch i j m w) (hk : k < H x.n+3)
    (ha : a<13) (hs : x.LayerStored m a k A)
    (he : x.layerBase a k+x.layerSize ≤ x.layerBase i j ∨
      x.layerBase i j+x.layerSize ≤ x.layerBase a k) : x.LayerStored w a k A := by
  intro t
  have hl := Nat.add_lt_add_left (x.localWord t).isLt (x.layerBase a k)
  have hu : x.layerBase a k+x.layerSize ≤ block x.n 13 :=
    (x.layer_end a ⟨k,hk⟩).trans (x.row_room ha)
  rw [h _ (hl.trans_le hu) (by omega)]
  exact hs _

end Touch

end

end BSV2.RAM.Main.Job
