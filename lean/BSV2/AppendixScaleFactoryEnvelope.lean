import BSV2.AppendixScaleFactoryInPlace

/-! Separate the one-time work from SIMD packing. The envelope X bounds
the height-polynomial parameters, not the large grid volume N. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r : ℕ}

structure Envelope (b G F N U n X : ℕ) : Prop where
  large : 100000≤X
  rate : Axis.buildRate b≤X
  axes : G+1≤X
  stride : F≤N
  size : 0<N
  order : 0<U
  rank : U≤X
  layers : n≤X

namespace Envelope
variable (h : Envelope b G F N U n X)
include h

theorem rate_bound : max (monoRate b G U) (282+423*G) ≤ 2*X^35 := by
  have hl := h.large
  have hu := h.rank
  have hg := h.axes
  have hv : ShortCost.bits U ≤ X := (Product.bits_le h.order).trans hu
  have he : (G+1)*(Axis.buildRate b*U*(ShortCost.bits U)^32)≤X^35 := by
    apply (Nat.mul_le_mul hg (Nat.mul_le_mul (Nat.mul_le_mul h.rate hu)
      (Nat.pow_le_pow_left hv 32))).trans_eq
    ring
  have hx : X^2≤X^35 := Nat.pow_le_pow_right (by omega) (by decide)
  have hy : 100000*X≤X^2 := by rw [sq];exact Nat.mul_le_mul_right X hl
  unfold monoRate
  omega

theorem build_bound : buildCharge b G N U≤3*(N*X^35) := by
  have hr := Nat.mul_le_mul_left N h.rate_bound
  rw [show N*(2*X^35)=2*(N*X^35) by ring] at hr
  have hl := h.large
  have hx : X≤X^35 := Nat.le_self_pow (by decide) _
  have hn := Nat.le_mul_of_pos_left (X^35) h.size
  unfold buildCharge
  omega

theorem setup_bound : setup b G N U n+116≤N*X^37 := by
  have hpos := h.size
  have hl := h.large
  have hu := h.rank
  have hg := h.axes
  have hi := Nat.mul_le_mul hu (Nat.add_le_add_left (Nat.mul_le_mul_left 28 hu) 20)
  have h1 : U*(20+28*U) ≤ 48*X^2 := hi.trans (by nlinarith only [hl])
  have h2 : N*(60+338*G)≤398*(N*X) := by
    rw [mul_left_comm 398]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 := Nat.mul_le_mul h.layers h.build_bound
  rw [show X*(3*(N*X^35))=3*(N*X^36) by ring] at h3
  have h4 : X^2≤N*X^36 := (Nat.pow_le_pow_right (by omega : 0<X)
    (by decide : 2≤36)).trans (Nat.le_mul_of_pos_left _ hpos)
  have h5 := Nat.mul_le_mul_left N (Nat.le_self_pow (by decide : 36≠0) X)
  have h6 := Nat.mul_le_mul_left (N*X^36) hl
  rw [show N*X^36*X=N*X^37 by ring] at h6
  have h7 := Nat.le_mul_of_pos_left X hpos
  unfold setup inverseTime
  omega

theorem geometry :
    width G F U≤3*(N*X^2) ∧ pitch G F N N U≤70*(N*X^2) ∧
    G*F≤N*X ∧ Grid.Clock.extent G F≤6*(N*X) ∧ constSize U≤43*(N*X^2) := by
  have hn := h.size
  have hl := h.large
  have hu := h.rank
  have hg := h.axes
  have hG : G≤X := by omega
  have h₁ := Nat.mul_le_mul hG h.stride
  rw [Nat.mul_comm X N] at h₁
  have h₂ := Nat.mul_le_mul h₁ hu
  rw [Nat.mul_assoc N,← sq] at h₂
  have h₃ := Nat.mul_le_mul_left N hu
  have h₄ := Nat.pow_le_pow_left hu 2
  have h₅ := Nat.le_mul_of_pos_left (X^2) hn
  have h₆ := Nat.mul_le_mul_left N (Nat.le_self_pow (by decide : 2≠0) X)
  have h₇ := Nat.le_mul_of_pos_left X hn
  have h₈ := Nat.le_mul_of_pos_right N (show 0<X by omega)
  unfold width pitch offset Axis.room constSize extSize Grid.Clock.extent Grid.reserved
  omega
end Envelope

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
