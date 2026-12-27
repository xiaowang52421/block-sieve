import BSV2.RAMSwitchTurn
import BSV2.RAMSwitchTake

/-! The compressed output of the tile stack omits unused whole
words. Every word of the target has its storage certificate. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

namespace Params
variable [NeZero b]

theorem writeBands (h : Params Γ b n P) (hu : Frozen Γ u) (hv : Frozen Γ v)
    (hs : ∀ x, Tile.Mask (Γ.mem x) (v x) (Tile.flips (grid (fromRow (A x)))))
    (he : ∀ x, u x+bands b (n x) (P x) ≤ v x) :
    Work Γ (fun x => bands b (n x) (P x)) (fun x w =>
      Keeps (u x) (bands b (n x) (P x)) (Γ.mem x) w ∧
        Striped w (u x) (A x ∘ site (P:=P x) (h.pos x))) := by
  let V x (r : Fin (groups b (n x) (P x)*(P x).len (n x))) (i : Fin (P x).e) :=
    packGroup (A x ∘ site (P:=P x) (h.pos x)) r.divNat (r.modNat,i)
  refine (Work.matrix (V:=V) hu (h.groups.mul h.length).num h.rank ?_).post ?_
  · intro Y Δ f p r j cr cj H
    have z y := (hs (f y)).right (H y) (he _)
    obtain ⟨cd,cw⟩ := cr.splitDigit (i:=r) (h.length p)
    exact (h.scope p).takeBand (d:=fun y => (r y).divNat) (w:=fun y => (r y).modNat)
      (j:=j) (hv p) z cd cw cj
  intro x w hw
  refine ⟨hw.1,fun d r i => ?_⟩
  let d' : Fin (groups b (n x) (P x)) := d
  have g := hw.2 (digit d' r) i
  dsimp only [V] at g
  rw [(digit_split d' r).1,(digit_split d' r).2] at g
  exact g

theorem writeRows (h : Params Γ b n P) (hu : Frozen Γ u) (hv : Frozen Γ v)
    (hs : ∀ x, Tile.Mask (Γ.mem x) (v x) (Tile.flips (grid (fromBand (F x)))))
    (he : ∀ x, u x+count (n x) (P x) (width b (n x)) ≤ v x) :
    Work Γ (fun x => count (n x) (P x) (width b (n x))) (fun x w =>
      Keeps (u x) (count (n x) (P x) (width b (n x))) (Γ.mem x) w ∧
        Stored (P:=P x) w (u x) (deposit (site (h.pos x)) (F x))) := by
  let V x (r : Fin (count (n x) (P x) (width b (n x)))) (l : Fin (width b (n x))) :=
    deposit (site (h.pos x)) (F x) ((parts r).1,l,(parts r).2)
  refine (Work.fill (F:=fun x r => Rep (V x r)) hu h.size.num ?_).post ?_
  · intro Y Δ f p i ci hi H
    let r y : Fin (count (n (f y)) (P (f y)) (width b (n (f y)))) := ⟨i y,hi y⟩
    have z y := (hs (f y)).right (H y) ((Nat.add_le_add_left (hi y).le _).trans (he _))
    obtain ⟨cj,cu,ck,ca⟩ := ci.num.parts4 (i:=r) (h.lines p) (h.cols p) (h.rank p)
    exact ((h.scope p).takeRow (j:=fun y => (parts (r y)).1) (z:=fun y => (parts (r y)).2)
      (hv p) z cj cu ck ca).emit
  intro x w hw
  refine ⟨hw.1,fun j d => ?_⟩
  have g := hw.2 (number (j,d))
  dsimp only [V] at g
  rw [parts_number] at g
  exact g

end Params
end BSV2.RAM.Switch
