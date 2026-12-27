import BSV2.RAMSwitchFrame

/-! Each input to the tile stack is loaded in one packed read
or filled with the zero word. No inactive address is read. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

namespace Params
variable [NeZero b] {r : ∀ x, Fin (tiles b (n x) (P x))}
    {j : ∀ x, Lane b (H (n x))}

theorem readRow (h : Params Γ b n P) (ha : Quick Γ a)
    (hs : ∀ x, Stored (Γ.mem x) (a x) (A x))
    (hr : Quick Γ (fun x => (r x).val)) (hl : Quick Γ (fun x => (j x).val)) :
    PackedQuery Γ (fun x => grid (fromRow (A x)) (r x) (j x)) := by
  let z x := parts (r x)
  obtain ⟨cj,cu,cd,ce⟩ := h.position (i:=r) hr
  have ck := (cd.mul h.lane.num).add hl
  have e := ((((cj.mul h.lines.num).add cu).mul h.cols.num).add ck).mul h.rank.num
  have loc := ha.add (e.add ce)
  apply PackedQuery.casesOn (ck.less h.cols.num)
  · intro Y Δ f p ht
    have repr y := hs (f y) (z (f y)).1
      ((z (f y)).2.1,⟨_,ht y⟩,(z (f y)).2.2.2)
    have R := PackedQuery.read (loc.scope p) (p.wide h.span) (fun y => by
      rw [p.memory y]; exact repr y)
      (V:=fun y l => A (f y) ((z (f y)).1,l,(z (f y)).2.1,⟨_,ht y⟩,(z (f y)).2.2.2))
    exact R.congr fun y => (row_real _ (z (f y)) (j (f y)) (ht y)).symm
  intro Y Δ f p ht
  exact (PackedQuery.blank (h.lane p.live) (p.wide h.span)).congr fun y =>
    (row_fill _ (z (f y)) (j (f y)) (ht y)).symm

theorem readBand (h : Params Γ b n P) (ha : Quick Γ a)
    (hs : ∀ x, Striped (Γ.mem x) (a x) (F x))
    (hr : Quick Γ (fun x => (r x).val)) (hl : Quick Γ (fun x => (j x).val)) :
    PackedQuery Γ (fun x => grid (fromBand (F x)) (r x) (j x)) := by
  let z x := parts (r x)
  obtain ⟨cj,cu,cd,ce⟩ := h.position (i:=r) hr
  have ck := (cu.mul h.lane.num).add hl
  have cw := ck.add (h.rows.num.mul cj)
  have loc := ha.add ((((cd.mul h.length.num).add cw).mul h.rank.num).add ce)
  apply PackedQuery.casesOn (ck.less h.rows.num)
  · intro Y Δ f p ht
    let w y := row (P:=P (f y)) (z (f y)).1 (z (f y)).2.1 (j (f y)) (ht y)
    have repr y := hs (f y) (z (f y)).2.2.1 (w y) (z (f y)).2.2.2
    have R := PackedQuery.read (loc.scope p) (p.wide h.span) (fun y => by
      rw [p.memory y]; exact repr y)
      (V:=fun y => packGroup (F (f y)) (z (f y)).2.2.1 (w y,(z (f y)).2.2.2))
    exact R.congr fun y => (band_real _ (z (f y)) (j (f y)) (ht y)).symm
  intro Y Δ f p ht
  exact (PackedQuery.blank (h.lane p.live) (p.wide h.span)).congr fun y =>
    (band_fill _ (z (f y)) (j (f y)) (ht y)).symm

end Params
end BSV2.RAM.Switch
