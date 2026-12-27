import BSV2.RAMSwitchLoad
import BSV2.RAMRowFetch

/-! Full tile stacks built and transposed from the corresponding
source array in either direction. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

def turning {S : ℕ} (b n : ℕ) (P : Layout S) := Tile.cost b (depth b n) (tiles b n P)

namespace Params
variable [NeZero b]

theorem rowsToTiles (h : Params Γ b n P) (ha : Frozen Γ a) (hv : Frozen Γ v)
    (hs : ∀ x, Stored (Γ.mem x) (a x) (A x))
    (he : ∀ x, a x+count (n x) (P x) (width b (n x)) ≤ v x) :
    Work Γ (fun x => turning b (n x) (P x)) (fun x w =>
      Keeps (v x) (area b (n x) (P x)) (Γ.mem x) w ∧
        Tile.Mask w (v x) (Tile.flips (grid (fromRow (A x))))) := by
  apply Tile.turn hv h.boxes h.exponent h.lane h.space
  intro Y Δ f p r j hr hj hk
  exact (h.scope p).readRow (r:=r) (j:=j) (ha p) (fun y => (hs _).left (hk y) (he _)) hr hj

theorem bandsToTiles (h : Params Γ b n P) (ha : Frozen Γ a) (hv : Frozen Γ v)
    (hs : ∀ x, Striped (Γ.mem x) (a x) (F x)) (he : ∀ x, a x+bands b (n x) (P x) ≤ v x) :
    Work Γ (fun x => turning b (n x) (P x)) (fun x w =>
      Keeps (v x) (area b (n x) (P x)) (Γ.mem x) w ∧
        Tile.Mask w (v x) (Tile.flips (grid (fromBand (F x))))) := by
  apply Tile.turn hv h.boxes h.exponent h.lane h.space
  intro Y Δ f p r j hr hj hk
  exact (h.scope p).readBand (r:=r) (j:=j) (ha p) (fun y => (hs _).left (hk y) (he _)) hr hj

end Params
end BSV2.RAM.Switch
