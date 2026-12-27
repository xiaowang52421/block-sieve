import BSV2.LunaEdgesLabels
import BSV2.LunaSpaceMidProgram
import BSV2.LunaRateMid

/-! Integer bounds for evaluating the midpoint labels in a fixed word. -/
namespace BSV2.Grid
open BSV2.RAM.Lookup (midpoint_bound log_le)
variable {N S x : ℕ}

theorem midpointA_le (hN : 0 < N) (hx : 0 < x) (hx' : x ≤ N^4) :
    midpointA midpointSum N x ≤ 2*N^4 + N^8 := by
  have hq := slot_range hN hx
  have hc : midpointSum N (slot N x) ≤ 2*N^4 := by
    have h := midpoint_bound N (slot N x-N)
    rw [Nat.add_sub_of_le hq.1] at h
    calc
      _ ≤ 2*N^3*(slot N x-N) := h
      _ ≤ 2*N^3*N := Nat.mul_le_mul_left _ (by omega)
      _ = 2*N^4 := by ring
  have hn : N^3*(N*x - slot N x * 2^(Nat.log 2 x)) ≤ N^8 := calc
    _ ≤ N^3*(N*x) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ ≤ N^3*(N*N^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx')
    _ = N^8 := by ring
  exact Nat.add_le_add hc ((Nat.div_le_self ..).trans hn)

theorem midpointRaw_le (hN : 4 ≤ N) (hS : S ≤ N^4) (hx : 0 < x) (hx' : x ≤ N^4) :
    midpointRaw midpointSum N S x ≤ (N+2)^20 := by
  have hN' : 0 < N := by omega
  have h16 : 16 ≤ (N+2)^2 := by nlinarith
  have hn : N^4 ≤ (N+2)^4 := Nat.pow_le_pow_left (by omega) _
  have hs : S ≤ (N+2)^4 := hS.trans hn
  have hl : Nat.log 2 x ≤ (N+2)^4 := ((log_le x).trans hx').trans hn
  have ha : midpointA midpointSum N x ≤ (N+2)^9 := calc
    _ ≤ 2*N^4 + N^8 := midpointA_le hN' hx hx'
    _ ≤ 2*(N+2)^8 + (N+2)^8 := by
      have h : N^4 ≤ (N+2)^8 := hn.trans (Nat.pow_le_pow_right (by omega) (by decide))
      have h' : N^8 ≤ (N+2)^8 := Nat.pow_le_pow_left (by omega) _
      omega
    _ = 3*(N+2)^8 := by ring
    _ ≤ (N+2)*(N+2)^8 := Nat.mul_le_mul_right _ (by omega)
    _ = (N+2)^9 := by ring
  have he : (N+2)^10 ≤ (N+2)^15 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    midpointRaw midpointSum N S x ≤ 16*S*Nat.log 2 x + 16*S*midpointA midpointSum N x :=
      Nat.add_le_add_left (Nat.div_le_self ..) _
    _ ≤ (N+2)^2*(N+2)^4*(N+2)^4 + (N+2)^2*(N+2)^4*(N+2)^9 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul h16 hs) hl)
        (Nat.mul_le_mul (Nat.mul_le_mul h16 hs) ha)
    _ = (N+2)^10 + (N+2)^15 := by ring
    _ ≤ 2*(N+2)^15 := by omega
    _ ≤ (N+2)^16 := by
      calc
        _ ≤ (N+2)*(N+2)^15 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    _ ≤ (N+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)

theorem midTag_room {n S x : ℕ} (hS : S ≤ n.sqrt) (hx : x ≤ n.sqrt) (hp : 0 < x) :
    16*cutoff n S + midpointRaw midpointSum (midSize n) S x + 24 ≤ (midSize n+2)^30 := by
  let N := midSize n
  have hN : 4 ≤ N := by
    change 2^2 ≤ 2^midBits n
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold midBits; omega)
  have hn : n < N^4 := lt_midSize_pow n
  have hs : S ≤ N^4 := (hS.trans (Nat.sqrt_le_self _)).trans hn.le
  have hx' : x ≤ N^4 := (hx.trans (Nat.sqrt_le_self _)).trans hn.le
  have hh : H n ≤ N^4 := by
    unfold H
    have h := Nat.log_le_self 2 n.sqrt
    have h' := (Nat.sqrt_le_self n)
    omega
  have hc : 16*cutoff n S ≤ (N+2)^11 := calc
    _ ≤ 32*N^8 := by
      unfold cutoff
      calc
        _ = 32 * (H n * S) := by ring
        _ ≤ 32 * (N^4 * N^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hs)
        _ = _ := by ring
    _ ≤ (N+2)^3*(N+2)^8 := Nat.mul_le_mul (by
      have : 6 ≤ N+2 := by omega
      exact (by decide : 32 ≤ 6^3) |>.trans (Nat.pow_le_pow_left this _))
      (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have hr := midpointRaw_le hN hs hp hx'
  have hc' : (N+2)^11 ≤ (N+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have h24 : 24 ≤ (N+2)^20 := by
    have : 24 ≤ (N+2)^2 := by nlinarith
    exact this.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ht : 3*(N+2)^20 ≤ (N+2)^21 := by
    calc
      _ ≤ (N+2)*(N+2)^20 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact (show 16*cutoff n S + midpointRaw midpointSum N S x + 24 ≤ 3*(N+2)^20 by
    have := hc.trans hc'
    omega).trans (ht.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end BSV2.Grid
