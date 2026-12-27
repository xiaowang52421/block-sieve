import BSV2.RAMQuickLane

/-! Basic bit-plane operations on quick queries. -/
namespace BSV2.Appendix.Gen.Emit
open RAM RAM.Planes
variable {X : Type} {Γ : Frame X} {b : ℕ} [NeZero b] {z w L : X → ℕ}
  {v : ∀ x, V b (L x)} {i : ∀ x, Fin (L x)} {a c : X → ZMod b}

namespace Quick

theorem sumVal (ha : Quick Γ (fun x => (a x).val)) (hc : Quick Γ (fun x => (c x).val)) :
    Quick Γ (fun x => (a x+c x).val) :=
  ((ha.add hc).rem (.const b) fun _ => NeZero.pos b).congr fun _ => (ZMod.val_add ..).symm

theorem broadcastVal (hl : Quick Γ L) (ha : Quick Γ (fun x => (a x).val))
    (hs : Wide Γ (fun x => 2^(b*L x))) :
    Quick Γ (fun x => Planes.uniform (L x) (a x)) := by
  have ht := hl.twoPow (hs.mono fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (NeZero.pos b)))
  have u := (ht.sub (.const 1)).rem ht (fun _ => by positivity)
  exact u.shiftL (ha.mul hl) (hs.mono fun x => (uniform_rep (L x) (a x)).1.le)

theorem blank (hl : Quick Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) :
    Quick Γ (fun x => Planes.uniform (L x) (0:ZMod b)) :=
  hl.broadcastVal (a:=fun _ => 0) (.const _) hs

omit [NeZero b] in
theorem loadRep (ha : Quick Γ w) (hs : Wide Γ (fun x => 2^(b*L x)))
    (h : ∀ x, Rep (v x) (Γ.mem x (w x))) : Quick Γ (fun x => Γ.mem x (w x)) :=
  ha.read (fun _ => rfl) (hs.mono fun x => (h x).1.le)

theorem incrementLane (hl : Quick Γ L) (hi : Quick Γ (fun x => (i x).val))
    (ha : Quick Γ w) (hs : Wide Γ (fun x => 2^(b*L x)))
    (h : ∀ x, Rep (v x) (Γ.mem x (w x))) (hc : Quick Γ (fun x => (c x).val)) :
    Quick Γ (fun x => Planes.replace (Γ.mem x (w x)) (i x) (v x (i x))
      (v x (i x)+c x)) := by
  have hz := ha.loadRep hs h
  exact hl.replaceLane hi hz h ((hl.lane hi hz h).sumVal hc) hs

end Quick
end BSV2.Appendix.Gen.Emit
