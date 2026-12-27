import BSV2.Fourier

/-! Three low digits of a label. V and Y are flattened as u+r*j. -/
namespace BSV2
open Finset

def third (u : ℕ) := (u+2)/3

theorem third_ge (u : ℕ) : u ≤ 3*third u := by unfold third; omega
theorem third_pos {u : ℕ} (hu : 0 < u) : 0 < third u := by unfold third; omega

structure Layout (S : ℕ) where
  e : ℕ
  r : ℕ
  N : ℕ
  rankPos : 0 < e
  lanesPos : 0 < r
  periodPos : 0 < N
  space : S ≤ third e * third r * third N

namespace Layout
variable {S n l i j k : ℕ} (P : Layout S)

def from_length (e r N : ℕ) (he : 0 < e) (hr : 0 < r) (hN : 0 < N)
    (h : 32*S ≤ e*r*N) : Layout S where
  e := e
  r := r
  N := N
  rankPos := he
  lanesPos := hr
  periodPos := hN
  space := by
    have h' := Nat.mul_le_mul (Nat.mul_le_mul (third_ge e) (third_ge r)) (third_ge N)
    have h1 : 32*S ≤ 27*(third e * third r * third N) := by
      convert h.trans h' using 1
      ring
    omega

def a (l : ℕ) := l%S % third P.e
def mid (l : ℕ) := l%S / third P.e
def u (l : ℕ) := P.mid l % third P.r
def c (l : ℕ) := P.mid l / third P.r
def lane (l : ℕ) := P.u l + P.r*(l/S)
def len (n : ℕ) := P.r*(H n + 3)
def readLabel (a c w : ℕ) := a + third P.e * (w%P.r) +
    third P.e * third P.r * c + S*(w/P.r)

theorem a_lt (l : ℕ) : P.a l < third P.e := Nat.mod_lt _ (third_pos P.rankPos)
theorem u_lt (l : ℕ) : P.u l < third P.r := Nat.mod_lt _ (third_pos P.lanesPos)

theorem c_lt (hs : 0 < S) (l : ℕ) : P.c l < third P.N := by
  apply (Nat.div_lt_iff_lt_mul (third_pos P.lanesPos)).mpr
  apply (Nat.div_lt_iff_lt_mul (third_pos P.rankPos)).mpr
  apply (Nat.mod_lt l hs).trans_le
  rw [Nat.mul_comm _ (third P.e), Nat.mul_comm (third P.N), ← Nat.mul_assoc]
  exact P.space

theorem as_lt (i j k : ℕ) : P.a i + P.a j + P.a k < P.e :=
  BlockSieve.three_radices_no_wrap _ _ _ _ (P.a_lt i) (P.a_lt j) (P.a_lt k)
theorem us_lt (i j k : ℕ) : P.u i + P.u j + P.u k < P.r :=
  BlockSieve.three_radices_no_wrap _ _ _ _ (P.u_lt i) (P.u_lt j) (P.u_lt k)
theorem cs_lt (hs : 0 < S) (i j k : ℕ) : P.c i + P.c j + P.c k < P.N :=
  BlockSieve.three_radices_no_wrap _ _ _ _ (P.c_lt hs i) (P.c_lt hs j) (P.c_lt hs k)

theorem u_small (l : ℕ) : P.u l < P.r := by
  have h := P.us_lt l l l
  omega

theorem lane_lt (h : l/S ≤ H n + 2) : P.lane l < P.len n := by
  have h' := Nat.mul_le_mul_left P.r (Nat.succ_le_succ h)
  rw [Nat.mul_succ] at h'
  exact (show P.u l + P.r*(l/S) < P.r*(l/S) + P.r by have := P.u_small l; omega).trans_le h'

theorem low_digit (l : ℕ) :
    P.a l + third P.e * P.u l + third P.e * third P.r * P.c l = l%S := by
  have h1 : P.a l + third P.e * P.mid l = l%S := Nat.mod_add_div .. 
  have h2 : P.u l + third P.r * P.c l = P.mid l := Nat.mod_add_div ..
  rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, h2,h1]

theorem lane_three (i j k : ℕ) :
    (P.lane i + P.lane j + P.lane k)/P.r = i/S + j/S + k/S ∧
    (P.lane i + P.lane j + P.lane k)%P.r = P.u i + P.u j + P.u k := by
  rw [Nat.div_mod_unique P.lanesPos]
  exact ⟨by unfold lane; ring, P.us_lt _ _ _⟩

theorem read_three (i j k : ℕ) :
    P.readLabel (P.a i + P.a j + P.a k) (P.c i + P.c j + P.c k)
      (P.lane i + P.lane j + P.lane k) = i+j+k := by
  unfold readLabel
  rw [(P.lane_three i j k).1, (P.lane_three i j k).2]
  have h1 := P.low_digit i
  have h2 := P.low_digit j
  have h3 := P.low_digit k
  simp only [Nat.mul_add]
  have := Nat.mod_add_div i S
  have := Nat.mod_add_div j S
  have := Nat.mod_add_div k S
  omega

theorem nonwrap_triple (hs : 0 < S) (i j k : ℕ) :
    P.a i + P.a j + P.a k < P.e ∧ P.c i + P.c j + P.c k < P.N ∧
      P.u i + P.u j + P.u k < P.r ∧
      P.readLabel (P.a i + P.a j + P.a k) (P.c i + P.c j + P.c k)
        (P.lane i + P.lane j + P.lane k) = i+j+k :=
  ⟨P.as_lt i j k,P.cs_lt hs i j k,P.us_lt i j k,P.read_three i j k⟩

end Layout
end BSV2

