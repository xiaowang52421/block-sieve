import BSV2.LunaEdgesLabels
import BSV2.LunaSpaceMidProgram

/-! Word bounds for evaluating the midpoint label at a positive argument. -/
namespace BSV2.RAM.Lookup
open Grid

structure MidBounds (N S x a B : ℕ) : Prop where
  n : N ≤ B
  s : S ≤ B
  xBound : x ≤ B
  k : Nat.log 2 x ≤ B
  t : 2^(Nat.log 2 x) ≤ B
  nx : N*x ≤ B
  qt : slot N x * 2^(Nat.log 2 x) ≤ B
  cube : N*N*N ≤ B
  num : (N*N*N)*(N*x - slot N x * 2^(Nat.log 2 x)) ≤ B
  den : 0 < slot N x * 2^(Nat.log 2 x)
  addr : a+(slot N x-N) ≤ B
  val : midpointSum N (slot N x) ≤ B
  topAddr : a+N ≤ B
  top : midpointSum N (2*N) ≤ B
  topPos : 0 < midpointSum N (2*N)
  s16 : 16*S ≤ B
  sk : 16*S*Nat.log 2 x ≤ B
  aval : midpointA midpointSum N x ≤ B
  prod : 16*S*midpointA midpointSum N x ≤ B
  result : midpointRaw midpointSum N S x ≤ B

private theorem midMul {D u v i j : ℕ} (hu : u ≤ D^i) (hv : v ≤ D^j) :
    u*v ≤ D^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul hu hv

private theorem midGrow {D u i j : ℕ} (hD : 0 < D) (hu : u ≤ D^i) (h : i ≤ j) :
    u ≤ D^j := hu.trans (Nat.pow_le_pow_right hD h)

private theorem midAdd {D u v i : ℕ} (hD : 2 ≤ D) (hu : u ≤ D^i) (hv : v ≤ D^i) :
    u+v ≤ D^(i+1) := by
  calc
    u+v ≤ D^i+D^i := Nat.add_le_add hu hv
    _ = D^i*2 := by ring
    _ ≤ D^i*D := Nat.mul_le_mul_left _ hD
    _ = D^(i+1) := (pow_succ ..).symm

theorem mid_bounds {N S x a B : ℕ} (hN : 4 ≤ N) (hS : S ≤ N^2)
    (hx : 0 < x) (hxN : x < N^4) (ha : a+N+1 ≤ B)
    (hB : (N+2)^20 ≤ B) (hD : 0 < midpointSum N (2*N)) :
    MidBounds N S x a B := by
  let D := N+2
  let k := Nat.log 2 x
  let t := 2^k
  let q := slot N x
  have d2 : 2 ≤ D := by dsimp [D]; omega
  have dp : 0 < D := by omega
  have bd (i : ℕ) (hi : i ≤ 20) : D^i ≤ B :=
    (Nat.pow_le_pow_right dp hi).trans hB
  have n1 : N ≤ D^1 := by simp only [pow_one]; dsimp [D]; omega
  have s2 : S ≤ D^2 := hS.trans (Nat.pow_le_pow_left (by dsimp [D]; omega) _)
  have x4 : x ≤ D^4 := hxN.le.trans (Nat.pow_le_pow_left (by dsimp [D]; omega) _)
  have k4 : k ≤ D^4 := (Nat.log_le_self 2 x).trans x4
  have t4 : t ≤ D^4 := (Nat.pow_log_le_self 2 hx.ne').trans x4
  have qr : N ≤ q ∧ q < 2*N := slot_range (by omega) hx
  have q2 : q ≤ D^2 := qr.2.le.trans (by dsimp [D]; nlinarith)
  have nx5 : N*x ≤ D^5 := midMul n1 x4
  have qt5 : q*t ≤ D^5 := (Nat.div_mul_le_self (N*x) t).trans nx5
  have cube3 : N*N*N ≤ D^3 := by
    simpa only [pow_one] using (midMul (midMul n1 n1) n1)
  have num8 : (N*N*N)*(N*x-q*t) ≤ D^8 :=
    midMul cube3 ((Nat.sub_le ..).trans nx5)
  have sum6 : midpointSum N q ≤ D^6 := by
    have h := midpoint_room N (q-N) (by omega)
    rw [show N+(q-N)=q by omega] at h
    exact h
  have corr8 : N^3*(N*x-q*t)/(q*t) ≤ D^8 := by
    rw [show N^3=N*N*N by ring]
    exact (Nat.div_le_self ..).trans num8
  have a9 : midpointA midpointSum N x ≤ D^9 := by
    change midpointSum N q + N^3*(N*x-q*t)/(q*t) ≤ D^9
    exact midAdd d2 (midGrow dp sum6 (by decide : 6 ≤ 8)) corr8
  have s164 : 16*S ≤ D^4 := by
    have h16 : 16 ≤ D^2 := by dsimp [D]; nlinarith
    exact midMul h16 s2
  have sk8 : 16*S*k ≤ D^8 := midMul s164 k4
  have prod13 : 16*S*midpointA midpointSum N x ≤ D^13 := midMul s164 a9
  have raw14 : midpointRaw midpointSum N S x ≤ D^14 := by
    change 16*S*k + 16*S*midpointA midpointSum N x / midpointSum N (2*N) ≤ D^14
    exact midAdd d2 (midGrow dp sk8 (by decide : 8 ≤ 13))
      ((Nat.div_le_self ..).trans prod13)
  refine ⟨n1.trans (bd 1 (by decide)),s2.trans (bd 2 (by decide)),
    x4.trans (bd 4 (by decide)),k4.trans (bd 4 (by decide)),
    t4.trans (bd 4 (by decide)),nx5.trans (bd 5 (by decide)),
    qt5.trans (bd 5 (by decide)),cube3.trans (bd 3 (by decide)),
    num8.trans (bd 8 (by decide)),?_,?_,sum6.trans (bd 6 (by decide)),
    by omega,?_,hD,s164.trans (bd 4 (by decide)),sk8.trans (bd 8 (by decide)),
    a9.trans (bd 9 (by decide)),prod13.trans (bd 13 (by decide)),
    raw14.trans (bd 14 (by decide))⟩
  · exact Nat.mul_pos (by omega : 0 < q) (by positivity)
  · have h : q-N ≤ N := by omega
    exact (Nat.add_le_add_left h _).trans (by omega)
  · have h := midpoint_room N N le_rfl
    rw [show N+N=2*N by omega] at h
    exact h.trans (bd 6 (by decide))

end BSV2.RAM.Lookup