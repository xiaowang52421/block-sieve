import BSV2.AppendixScaleFactoryEnvelope

/-! Explicit peak bound. The two k-dependent terms are the unaltered
full array and the worst-case capacity of the compact scratch. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r : ℕ}
variable {t : ℕ}

namespace Envelope
variable (h : Envelope b G F N U n X)
include h

theorem storage :
    (board a G F N U n k).stop N U R ≤ a+k*(U*N)+R+N*X^4 := by
  obtain ⟨hw,hp,hf,he,hc⟩ := h.geometry
  have h1 := Nat.mul_le_mul h.layers hw
  have h2 := Nat.mul_le_mul h.layers hp
  rw [show X*(3*(N*X^2))=3*(N*X^3) by ring] at h1
  rw [show X*(70*(N*X^2))=70*(N*X^3) by ring] at h2
  have hn := h.size
  have hl := h.large
  have hu := h.rank
  have hg := h.axes
  have ht := h.layers
  have h3 := Nat.mul_le_mul_left N hu
  have h4 := Nat.le_mul_of_pos_left X hn
  have h5 := Nat.le_mul_of_pos_right N (show 0<X by omega)
  have h6 := Nat.mul_le_mul_left N (Nat.le_self_pow (by decide : 2≠0) X)
  have h7 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : 0<X) (by decide : 2≤3))
  have h8 := Nat.mul_le_mul_left (N*X^3) hl
  rw [show N*X^3*X=N*X^4 by ring] at h8
  simp only [Board.stop,board,Ports.block,Grid.Score.maskAt,Grid.Moves.mapSize,area,
    Nat.mul_comm U N]
  omega

theorem scalar (ht : t≤X) (hb : b*b+2*b≤X) (h32 : 2^32≤X) :
    max (max (width G F U) (pitch G F N N U))
      (max (Grid.Score.ceiling t G) (max (144*(2*U)+144) (max (b*b+2*b) (2^32)))) ≤ N*X^4 := by
  obtain ⟨hw,hp,_,_,_⟩ := h.geometry
  have hn := h.size
  have hl := h.large
  have hu := h.rank
  have hg := h.axes
  have h1 : Grid.Score.ceiling t G≤8192*X^2 := by
    calc
      _ ≤ 4096*X*(2*X) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) (by omega)
      _ = _ := by ring
  have h2 := Nat.le_mul_of_pos_left (X^2) hn
  have h3 := Nat.le_self_pow (by decide : 2≠0) X
  have h4 := Nat.mul_le_mul_left (N*X^2) hl
  rw [show N*X^2*X=N*X^3 by ring] at h4
  have h5 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : 0<X) (by decide : 3≤4))
  omega

theorem need_bound (ht : t≤X) (hb : b*b+2*b≤X) (h32 : 2^32≤X) :
    denseNeed a b L G F N U n k R t ≤
      max (2^(b*L)) (a+k+2*(k*(U*N))+R+N*X^4) := by
  have hstop := h.storage (a:=a) (k:=k) (R:=R)
  have hm := h.scalar ht hb h32
  have hf := h.stride
  have hn := Nat.le_mul_of_pos_right N (Nat.pow_pos (n:=4) (show 0<X by have := h.large;omega))
  simp only [max_le_iff] at hm
  let peak := a+k+2*(k*(U*N))+R+N*X^4
  have hpeak : N*X^4 ≤ peak := Nat.le_add_left ..
  have hz : (board a G F N U n k).stop N U R+k*(U*N)≤peak := by unfold peak;omega
  have hright : peak ≤ max (2^(b*L)) peak := le_max_right ..
  have small := hpeak.trans hright
  have hx : k≤peak := by unfold peak;omega
  exact max_le
    (max_le (max_le
      (max_le (max_le (hm.2.2.2.1.trans small) (le_max_left ..))
        (max_le (hm.2.2.2.2.trans small) (hm.2.2.1.trans small)))
      (hm.2.1.trans small))
      (max_le (max_le (hf.trans (hn.trans small)) (hx.trans hright))
        (max_le (max_le (hm.1.1.trans small) (hm.1.2.trans small))
          ((Nat.le_add_right _ _).trans (hz.trans hright)))))
    (hz.trans hright)
end Envelope

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
