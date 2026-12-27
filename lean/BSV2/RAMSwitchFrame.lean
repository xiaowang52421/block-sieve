import BSV2.RAMSwitchMeaning
import BSV2.RAMRowShape

/-! Resource and indexing data for both transpose directions. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S a u v : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Data b (n x) (P x)} {F : ∀ x, Spectrum b (n x) (P x)}

structure Params (Γ : Frame X) (b : ℕ) (n : X → ℕ) (P : ∀ x, Layout (S x)) : Prop
    extends Shape Γ n (fun x => width b (n x)) P where
  exponent : Frozen Γ (fun x => depth b (n x))
  space : Wide Γ (fun x => 2^((b+1)*width b (n x)))

namespace Params

theorem scope (h : Params Γ b n P) (p : Live Γ Δ f) :
    Params Δ b (fun y => n (f y)) (fun y => P (f y)) :=
  ⟨h.toShape.scope p,h.exponent.scope p,p.wide h.space⟩

theorem span (h : Params Γ b n P) : Wide Γ (fun x => 2^(b*width b (n x))) :=
  h.space.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem boxes (h : Params Γ b n P) : Frozen Γ (fun x => tiles b (n x) (P x)) :=
  (((h.height.add (.const 3)).mul h.lines).mul h.groups).mul h.rank

theorem length (h : Params Γ b n P) : Frozen Γ (fun x => (P x).len (n x)) :=
  h.rows.mul (h.height.add (.const 3))

theorem bandCount (h : Params Γ b n P) : Frozen Γ (fun x => bands b (n x) (P x)) :=
  (h.groups.mul h.length).mul h.rank

theorem areaSize (h : Params Γ b n P) : Frozen Γ (fun x => area b (n x) (P x)) :=
  h.boxes.mul (h.lane.add h.lane)

theorem position (h : Params Γ b n P) {i : ∀ x, Fin (tiles b (n x) (P x))}
    (hi : Quick Γ (fun x => (i x).val)) :
    Quick Γ (fun x => (parts (i x)).1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.2.1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.2.2.val) :=
  hi.parts4 (i:=i) h.lines.num h.groups.num h.rank.num

theorem source (h : Params Γ b n P) {z : ∀ x, Box b (n x) (P x)}
    (hj : Quick Γ (fun x => (z x).1.val)) (hu : Quick Γ (fun x => (z x).2.1.val))
    (hd : Quick Γ (fun x => (z x).2.2.1.val)) (ha : Quick Γ (fun x => (z x).2.2.2.val))
    (hv : Quick Γ v) : Quick Γ (fun x => Tile.start (v x) (depth b (n x)) (number (z x)).val) :=
  hv.add ((hj.combine4 (z:=z) hu hd ha h.lines.num h.groups.num h.rank.num).mul
    (h.lane.num.add h.lane.num))

end Params
end BSV2.RAM.Switch
