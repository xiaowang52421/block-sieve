import BSV2.RAMQuickWords
import BSV2.RAMImage

/-! A canonical value lets a query return a packed word on either
branch without inspecting its lanes. -/
namespace BSV2.RAM.Planes
variable {b L z w : ℕ} [NeZero b] {v : V b L}

omit [NeZero b] in
theorem Rep.unique (h : Rep v z) (g : Rep v w) : z=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b*L
  · have hl : 0<L := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    have hd := (Nat.div_lt_iff_lt_mul hl).mpr hi
    let a : ZMod b := i/L
    let l : Fin L := ⟨i%L,Nat.mod_lt _ hl⟩
    have e : a.val*L+l.val=i := by
      change ((↑(i/L) : ZMod b).val)*L+i%L=i
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hd,mul_comm,Nat.div_add_mod]
    have c : z.testBit (a.val*L+l.val) = w.testBit (a.val*L+l.val) := by
      rw [Bool.eq_iff_iff,h.2,g.2]
    rwa [e] at c
  have he := Nat.pow_le_pow_right (by decide : 0<2) (not_lt.mp hi)
  rw [Nat.testBit_lt_two_pow (h.1.trans_le he),Nat.testBit_lt_two_pow (g.1.trans_le he)]

theorem Rep.canonical (h : Rep v z) : z=encode v := h.unique (encode_rep _)

end BSV2.RAM.Planes

namespace BSV2.RAM
open Appendix.Gen.Emit Planes
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a : X → ℕ} {V W : ∀ x, Planes.V b (L x)}

def PackedQuery (Γ : Frame X) (V : ∀ x, Planes.V b (L x)) :=
  Quick Γ (fun x => encode (V x))

namespace PackedQuery

theorem read (ha : Quick Γ a) (hs : Wide Γ (fun x => 2^(b*L x)))
    (h : ∀ x, Rep (V x) (Γ.mem x (a x))) : PackedQuery Γ V :=
  (ha.loadRep hs h).congr fun x => (h x).canonical

theorem blank (hl : Quick Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) :
    PackedQuery Γ (fun x => (0 : Planes.V b (L x))) :=
  (hl.blank hs).congr fun _ => (uniform_rep ..).canonical

omit [NeZero b] in
theorem congr (h : PackedQuery Γ V) (e : ∀ x, V x=W x) : PackedQuery Γ W :=
  (funext e : V=W) ▸ h

omit [NeZero b] in
theorem scope (h : PackedQuery Γ V) (p : View Γ Δ f) :
    PackedQuery Δ (fun y => V (f y)) :=
  Quick.scope h p

theorem emit (h : PackedQuery Γ V) : ∃ z, Quick Γ z ∧ ∀ x, Rep (V x) (z x) :=
  ⟨_,h,fun _ => encode_rep _⟩

omit [NeZero b] in
theorem casesOn {P : X → Prop} (h : Test Γ P)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, P (f y)) → PackedQuery Δ (fun y => V (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬ P (f y)) → PackedQuery Δ (fun y => V (f y))) :
    PackedQuery Γ V :=
  h.casesOn (a:=fun x => encode (V x)) (fun p e => yes p e) (fun p e => no p e)

end PackedQuery
end BSV2.RAM
