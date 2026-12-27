import BSV2.RAMSwitchFrame

/-! Recover the address of a transposed word from its final address.
Each quotient is taken by a proved positive dimension. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

namespace Params
variable [NeZero b]

theorem takeBand (h : Params Γ b n P) (hv : Quick Γ v)
    (hs : ∀ x, Tile.Mask (Γ.mem x) (v x) (Tile.flips (grid (fromRow (A x)))))
    {d : ∀ x, Wave.Group b (H (n x)) (P x).N} {w : ∀ x, Fin ((P x).len (n x))}
    {j : ∀ x, Fin (P x).e}
    (hd : Quick Γ (fun x => (d x).val)) (hw : Quick Γ (fun x => (w x).val))
    (hj : Quick Γ (fun x => (j x).val)) :
    PackedQuery Γ (fun x => packGroup (A x ∘ site (P:=P x) (h.pos x)) (d x) (w x,j x)) := by
  have y x := (P x).lanesPos
  have level := hw.quot h.rows.num y
  have lo := hw.rem h.rows.num y
  have ln := lo.quot h.lane.num h.pos
  have s := lo.rem h.lane.num h.pos
  have t := h.source (z:=fun x => forwardBox (P:=P x) (d x) (w x) (j x)) level ln hd hj hv
  exact PackedQuery.read (t.add s) h.span fun x => forward_rep (hs x) (d x) (w x) (j x)

theorem takeRow (h : Params Γ b n P) (hv : Quick Γ v)
    (hs : ∀ x, Tile.Mask (Γ.mem x) (v x) (Tile.flips (grid (fromBand (F x)))))
    {j : ∀ x, Wave.Level (n x)} {z : ∀ x, WordIx (P x) (width b (n x))}
    (hj : Quick Γ (fun x => (j x).val)) (hu : Quick Γ (fun x => (z x).1.val))
    (hd : Quick Γ (fun x => (z x).2.1.val)) (he : Quick Γ (fun x => (z x).2.2.val)) :
    PackedQuery Γ (fun x l => deposit (site (h.pos x)) (F x) (j x,l,z x)) := by
  have q := hd.quot h.lane.num h.pos
  have r := hd.rem h.lane.num h.pos
  have t := h.source (z:=fun x => backwardBox (P:=P x) (b:=b) (j x) (z x)) hj hu q he hv
  exact PackedQuery.read (t.add r) h.span fun x => backward_rep (hs x) (j x) (z x)

end Params
end BSV2.RAM.Switch
