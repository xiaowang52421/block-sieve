import BSV2.AppendixProductFrequencyPair

/-! Empty lanes and the direct zero tests used at boundaries. -/
namespace BSV2.Appendix.Product.Machine.Freq
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


variable (W : PowerVec (ZMod b) E U)

theorem bilift_zero_left (y : Plane Q U → ZMod b) :
    W.bilift (linearProduct Q) 0 y=0 := by
  funext i
  simp [PowerVec.bilift,PowerVec.pack,PowerVec.unpack,PowerVec.decode,
    PowerVec.encode,linearProduct]

theorem bilift_zero_right (x : Plane Q U → ZMod b) :
    W.bilift (linearProduct Q) x 0=0 := by
  funext i
  simp [PowerVec.bilift,PowerVec.pack,PowerVec.unpack,PowerVec.decode,
    PowerVec.encode,linearProduct]

theorem test_zero {x y z : Plane Q U → ZMod b} {w : Plane (2*(2*Q)) U → ZMod b}
    (h : x=0 ∨ y=0 ∨ z=0 ∨ w=0) : test W x y z w=0 := by
  unfold test
  rcases h with rfl|rfl|rfl|rfl
  · rw [bilift_zero_left,bilift_zero_left]
    simp [pairing]
  · rw [bilift_zero_right,bilift_zero_left]
    simp [pairing]
  · have he : @PowerVec.prolong (ZMod b) _ Q U 0=0 := by
      funext i
      unfold PowerVec.prolong
      split <;> rfl
    rw [W.pack_pad,he,bilift_zero_right]
    simp [pairing]
  · simp [pairing]

variable [Fact (1<b)]

theorem zero_iff (hu : 0<U) (x y : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) (r : Fin L) :
    channel (result W.relation x y w) r = 0 ↔
      ∀ z, test W (channel x r) (channel y r) z (channel w r)=0 := by
  constructor
  · intro h z
    rw [← channel_test W hu,h]
    simp [pairing]
  intro h
  apply pairing_ext
  intro z
  rw [channel_test W hu,h]
  simp [pairing]

theorem zero_lane (hu : 0<U) {x y : Plane Q U → V b L}
    {w : Plane (2*(2*Q)) U → V b L} {r : Fin L}
    (h : channel x r=0 ∨ channel y r=0 ∨ channel w r=0) :
    channel (result W.relation x y w) r=0 := by
  apply (zero_iff W hu x y w r).mpr
  intro z
  exact test_zero W (by tauto)

end BSV2.Appendix.Product.Machine.Freq
