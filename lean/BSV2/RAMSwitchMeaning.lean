import BSV2.RAMSwitch

/-! A single tile read after the butterfly implements the exact
pullback in one direction and the zero-padded deposit in the other. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary
variable {b n S : ℕ} {P : Layout S}

theorem row_real (x : Data b n P) (z : Box b n P) (s : Lane b (H n))
    (h : index (N:=P.N) z.2.2.1 s < P.N) :
    fromRow x z s = fun l => x (z.1,l,z.2.1,⟨_,h⟩,z.2.2.2) := dite_eq_left h

theorem row_fill (x : Data b n P) (z : Box b n P) (s : Lane b (H n))
    (h : ¬ index (N:=P.N) z.2.2.1 s < P.N) : fromRow x z s = 0 := dite_eq_right h

theorem band_real (y : Spectrum b n P) (z : Box b n P) (s : Lane b (H n))
    (h : index (N:=P.r) z.2.1 s < P.r) :
    fromBand y z s = packGroup y z.2.2.1 (row (P:=P) z.1 z.2.1 s h,z.2.2.2) := dite_eq_left h

theorem band_fill (y : Spectrum b n P) (z : Box b n P) (s : Lane b (H n))
    (h : ¬ index (N:=P.r) z.2.1 s < P.r) : fromBand y z s = 0 := dite_eq_right h

theorem forward_value (x : Data b n P) (d : Group b (H n) P.N)
    (w : Fin (P.len n)) (a : Fin P.e) :
    Tile.flips (grid (fromRow x)) (number (forwardBox (P:=P) d w a))
        (slot (lanes_pos ..) w) =
      packGroup (x ∘ site (P:=P) (lanes_pos ..)) d (w,a) := by
  funext s
  change fromRow x (parts (number (forwardBox (P:=P) d w a))) s (slot (lanes_pos ..) w) = _
  rw [parts_number]
  have eq (l : Lane b (H n)) :
      fromRow x (forwardBox (P:=P) d w a) l (slot (lanes_pos ..) w) =
        packGroup (x ∘ site (P:=P) (lanes_pos ..)) d (w,a) l := by
    by_cases h : index d l < P.N
    · rw [row_real _ _ _ h,packGroup,dite_eq_left h]; rfl
    · rw [row_fill _ _ _ h,packGroup,dite_eq_right h]; rfl
  exact eq s

theorem backward_value (y : Spectrum b n P) (j : Level n) (u : WordIx P (width b n)) :
    Tile.flips (grid (fromBand y)) (number (backwardBox (P:=P) (b:=b) j u))
        (minor b (H n) u.2.1) =
      fun l => deposit (site (lanes_pos b (H n))) y (j,l,u) := by
  obtain ⟨q,k,a⟩ := u
  funext s
  change fromBand y (parts (number (backwardBox (P:=P) (b:=b) j (q,k,a)))) s (minor b (H n) k) = _
  rw [parts_number]
  have eq (l : Lane b (H n)) :
      fromBand y (backwardBox (P:=P) (b:=b) j (q,k,a)) l (minor b (H n) k) =
        deposit (site (lanes_pos b (H n))) y (j,l,q,k,a) := by
    rw [deposited y j q l k a]
    by_cases h : index (N:=P.r) q l < P.r
    · rw [band_real _ _ _ h,dite_eq_left h]
      simp only [backwardBox,packGroup,index_eq,dite_eq_left k.isLt]
    · rw [band_fill _ _ _ h,dite_eq_right h]; rfl
  exact eq s

theorem forward_rep {m : Mem} {v : ℕ} {x : Data b n P}
    (h : Tile.Mask m v (Tile.flips (grid (fromRow x)))) (d : Group b (H n) P.N)
    (w : Fin (P.len n)) (a : Fin P.e) :
    Rep (packGroup (x ∘ site (P:=P) (lanes_pos ..)) d (w,a))
      (m (Tile.start v (depth b n) (number (forwardBox (P:=P) d w a)).val+
        (slot (lanes_pos b (H n)) w).val)) := by
  rw [← forward_value]
  exact h _ _

theorem backward_rep {m : Mem} {v : ℕ} {y : Spectrum b n P}
    (h : Tile.Mask m v (Tile.flips (grid (fromBand y)))) (j : Level n)
    (u : WordIx P (width b n)) :
    Rep (fun l => deposit (site (lanes_pos b (H n))) y (j,l,u))
      (m (Tile.start v (depth b n) (number (backwardBox (P:=P) (b:=b) j u)).val+
        (minor b (H n) u.2.1).val)) := by
  rw [← backward_value]
  exact h _ _

end BSV2.RAM.Switch
