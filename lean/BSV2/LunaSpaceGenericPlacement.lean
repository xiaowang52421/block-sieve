import BSV2.LunaSpaceGeneric
import BSV2.AppendixScaleFactorySliceReserve

/-! Generic placement of a slice in a polynomially sized interval. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
namespace GenericSpace

theorem double_power (m c : ℕ) : (m+2)^(2*c) = ((m+2)^c)*((m+2)^c) := by
  rw [Nat.mul_comm 2 c, pow_mul, pow_two]

theorem gap {m c t b G F N U n k R Y : ℕ}
    (h : Envelope b G F N U (2*n) Y) (hNY : N*Y^4≤(m+2)^c)
    (hUN : U*N≤(m+2)^c) (hk : k≤(m+2)^c) (hr : R≤(m+2)^c) :
    Slice.buf (Slice.boardAt m (2*c) t) G F N U n k R+k*(U*N) ≤ Slice.dataAt m (2*c) t := by
  let X := (m+2)^c
  have hx : 0<X := Nat.pow_pos (by omega)
  have hxx : X≤X*X := Nat.le_mul_of_pos_left _ hx
  have hp : 4*(X*X) ≤ (m+2)^(2*c+3) := by
    rw [pow_add, double_power]
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ ((by decide : 4≤2^3).trans
      (Nat.pow_le_pow_left (by omega : 2≤m+2) 3))
  have hs := h.storage (a:=Slice.boardAt m (2*c) t) (k:=k) (R:=R)
  have hku := Nat.mul_le_mul hk hUN
  unfold Slice.buf Slice.dataAt
  change _ ≤ Slice.boardAt m (2*c) t + (m+2)^(2*c+3)
  change k*(U*N)≤X*X at hku
  change N*Y^4≤X at hNY
  change R≤X at hr
  omega

theorem data_extent {m c t U N k : ℕ} (hUN : U*N≤(m+2)^c) (hk : k≤(m+2)^c) :
    Slice.dataAt m (2*c) t+k*(U*N)≤Slice.endAt m (2*c) t := by
  have hku : k*(U*N)≤(m+2)^(2*c) :=
    (Nat.mul_le_mul hk hUN).trans_eq (double_power m c).symm
  have h1 := Nat.pow_le_pow_right (by omega : 0<m+2) (show 2*c+1≤2*c+3 by omega)
  have h2 := Nat.pow_le_pow_right (by omega : 0<m+2) (show 2*c≤2*c+3 by omega)
  have h3 : 3*((m+2)^(2*c+3))≤(m+2)^(2*c+5) := by
    calc
      _ ≤ (m+2)^(2*c+3)*(m+2)^2 := by
        rw [mul_comm 3]
        exact Nat.mul_le_mul_left _ ((by decide : 3≤2^2).trans
          (Nat.pow_le_pow_left (by omega : 2≤m+2) 2))
      _ = _ := by rw [← pow_add]
  unfold Slice.dataAt Slice.boardAt Slice.endAt
  omega

theorem end_bound {m c t : ℕ} (ht : t≤(m+2)^c) :
    Slice.endAt m (2*c) t≤(m+2)^(2*c+6) :=
  Slice.end_bound (c:=2*c) (p:=2*c+6)
    (ht.trans (Nat.pow_le_pow_right (by omega : 0<m+2) (show c≤2*c by omega))) le_rfl

theorem retain {m c t U N k : ℕ} {u v : Mem}
    (he : Slice.dataAt m (2*c) t+k*(U*N)≤Slice.endAt m (2*c) t)
    (hu : Untouched t (Slice.dataAt m (2*c) t+k*(U*N)) u v) :
    Keeps t ((m+2)^(2*c+5)) u v := fun i hi =>
  hu i (hi.imp_right fun hj => he.trans hj)

theorem retain_wide {m c t U N k : ℕ} {u v : Mem}
    (he : Slice.dataAt m (2*c) t+k*(U*N)≤Slice.endAt m (2*c) t)
    (hu : Untouched t (Slice.dataAt m (2*c) t+k*(U*N)) u v) :
    Keeps t ((m+2)^(2*c+6)) u v := by
  have hp := Nat.pow_le_pow_right (by omega : 0<m+2) (show 2*c+5≤2*c+6 by omega)
  have hr := retain he hu
  exact fun i hi => hr i (hi.imp_right fun hj => (Nat.add_le_add_left hp t).trans hj)

end GenericSpace
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

