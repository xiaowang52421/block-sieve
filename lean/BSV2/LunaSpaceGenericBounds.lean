import BSV2.LunaSpaceGeneric

/-! From polynomial input sizes to an explicit bound on the slice's peak. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
namespace GenericSpace

theorem dense_need (m c b L G F N U n k R a e : ℕ)
    (hN : 0<N) (hU : 0<U) (hF : F≤N) (hG : G≤2*H m) (hL : L≤H m)
    (hNp : N≤(m+2)^c) (hUp : U≤(m+2)^c) (hn : n≤(m+2)^c)
    (hk : k≤(m+2)^c) (he : e≤(m+2)^c) (ha : a≤(m+2)^c) (hr : R≤(m+2)^c) :
    denseNeed a b L G F N U n k R e ≤ (m+2)^(8*q b c) := by
  let X := (m+2)^(q b c)
  have hq : c≤q b c ∧ 2*b≤q b c ∧ 32≤q b c ∧ 3≤q b c ∧
      Axis.buildRate b≤q b c ∧ b*b+2*b≤q b c := by
    unfold q
    omega
  have hbase : 0<m+2 := by omega
  have hc : (m+2)^c≤X := Nat.pow_le_pow_right hbase hq.1
  have hqX : q b c≤X := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega : 2≤m+2) _)
  have h32 : 2^32≤X :=
    (Nat.pow_le_pow_right (by decide : 0<2) hq.2.2.1).trans
      (Nat.pow_le_pow_left (by omega : 2≤m+2) _)
  have hAX : G+1≤X := by
    calc
      G+1 ≤ 2*(m+2)+1 := by have := height_le m; omega
      _ ≤ 4*(m+2) := by omega
      _ ≤ (m+2)^3 := by
        calc
          _ ≤ (m+2)^2*(m+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2≤m+2) 2)
          _ = _ := by ring
      _ ≤ X := Nat.pow_le_pow_right hbase hq.2.2.2.1
  have hpow : 2^(b*L)≤X := by
    calc
      2^(b*L) ≤ 2^(b*H m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hL)
      _ = (2^(H m))^b := by rw [Nat.mul_comm b, pow_mul]
      _ ≤ ((m+2)^2)^b := Nat.pow_le_pow_left (height_pow m) _
      _ = (m+2)^(2*b) := by rw [pow_mul]
      _ ≤ X := Nat.pow_le_pow_right hbase hq.2.1
  have henv : Envelope b G F N U n X :=
    ⟨(by decide : 100000≤2^32) |>.trans h32, hq.2.2.2.2.1.trans hqX,
      hAX, hF, hN, hU, hUp.trans hc, hn.trans hc⟩
  have hd := need_of_envelope henv (he.trans hc) (hq.2.2.2.2.2.trans hqX) h32
    (hNp.trans hc) (ha.trans hc) (hk.trans hc) (hr.trans hc) hpow
  calc
    _ ≤ X^8 := hd
    _ = (m+2)^(8*q b c) := by dsimp [X]; rw [← pow_mul, Nat.mul_comm (q b c) 8]

theorem bounds {b m c B L l a G F N U n k R D j e : ℕ} (P : Bank.Plan b)
    (hN : 0<N) (hU : 0<U) (hF : F≤N) (hG : G≤2*H m) (hL : L≤H m)
    (hNp : N≤(m+2)^c) (hUp : U≤(m+2)^c) (hn : 2*n≤(m+2)^c)
    (hk : k≤(m+2)^c) (he : e≤(m+2)^c) (ha : a≤(m+2)^c) (hr : R≤(m+2)^c)
    (hB : (m+2)^(8*q b c)≤B)
    (hl : l=2 ∨ l=3) (hu : IsUnit (l:ZMod b))
    (hbase : P.stop≤a) (hcap : Grid.Clock.capacity P N R)
    (hD : 0<D) (hj : j<G/D) (hs : P.Sound) :
    Slice.Bounds P B L l a G F N U n k R D j e :=
  ⟨hN, hU, hF, hl, hu, hbase, hcap, hD, hj, hs,
    (dense_need m c b L G F N U (2*n) k R a e hN hU hF hG hL hNp hUp hn
      hk he ha hr).trans hB⟩

end GenericSpace
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

