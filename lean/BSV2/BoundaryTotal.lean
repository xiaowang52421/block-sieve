import BSV2.BoundaryCollection

/-!
Complete Section 6 counting statement. The sums count visits, field operations,
and the explicit generator and replay allowances of Lemma 2.3. They are not a
machine-level semantics for Lean's evaluation of the mathematical definitions.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell b C D lam : ℕ}

def setup (n m W H ell b lam C D : ℕ) (hl : lam=2 ∨ lam=3) : ℕ :=
  m + sieveLoops n m W H + scans n m W + classify n m W H ell +
    tableFillWork b H ell + gateBuild ell lam C D hl

def packetWork (n m W H ell : ℕ) :=
  m + tableCost m (packetCap H ell) + rootEnumeration n m W H ell + walks n m W H ell

/-- One phase pair or one exterior region, allowing four directed
packet paths. The outer regions may omit unused costs. -/
def band (n m W H ell b lam C : ℕ) (hl : lam=2 ∨ lam=3) :=
  directLoops n m W H ell + 4*packetWork n m W H ell +
    transposeWork n m W H ell b + gateWork n m W H ell b lam C hl

def repeatBands (x : ℕ) :=
  (∑ _a : Fin 64, ∑ _b : Fin 64, x) + ∑ _j : Fin 3, x

def total (n m W H ell b lam C D : ℕ) (hl : lam=2 ∨ lam=3) :=
  setup n m W H ell b lam C D hl + repeatBands (band n m W H ell b lam C hl)

def packetFactor := 1 + 70 + 4*974 + 402703310*16402

def bandFactor (b C : ℕ) :=
  990 + 4*packetFactor + 8*(volumeFactor b+3) + gateFactor b C

def factor (b C : ℕ) := (154 + 2*C) + 4099*bandFactor b C

theorem repeatBands_eq (x : ℕ) : repeatBands x = 4099*x := by
  simp [repeatBands,smul_eq_mul]
  ring

private theorem plus_bound {x y A B d : ℕ}
    (h1 : x ≤ A*W*ell^d) (h2 : y ≤ B*W*ell^d) : x+y ≤ (A+B)*W*ell^d := by
  rw [add_mul,add_mul]
  exact Nat.add_le_add h1 h2

private theorem scale_bound {x A d : ℕ}
    (k : ℕ) (h : x ≤ A*W*ell^d) : k*x ≤ (k*A)*W*ell^d := by
  rw [mul_assoc (k*A),mul_assoc k,← mul_assoc A]
  exact Nat.mul_le_mul_left _ h

private theorem extend_bound {x A i d : ℕ}
    (he : 64 ≤ ell) (hi : i ≤ d) (h : x ≤ A*W*ell^i) : x ≤ A*W*ell^d :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi))

private theorem linear_bound {x A : ℕ}
    (he : 64 ≤ ell) (d : ℕ) (h : x ≤ A*W) : x ≤ A*W*ell^d :=
  h.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem setup_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4)
    (hd : D+4 ≤ ell) (hl : lam=2 ∨ lam=3) (C : ℕ) :
    setup n m W H ell b lam C D hl ≤ (154+2*C)*W*ell^1 := by
  have hbig := big_height hell he
  have h1 : m ≤ 1*W*ell^1 := linear_bound he _ (by simpa using hw)
  have h2 : sieveLoops n m W H ≤ 34*W*ell^1 := by
    rw [pow_one]
    exact (sieveLoops_le ..).trans (sieveWork_le hm hH hell hw hbig)
  have h3 : scans n m W ≤ 48*W*ell^1 := by rw [pow_one]; exact scans_le hm hH hell he hw
  have h4 : classify n m W H ell ≤ 69*W*ell^1 := by rw [pow_one]; exact classify_le hH hell he hw n
  have h5 : tableFillWork b H ell ≤ 2*W*ell^1 := by
    apply linear_bound he
    exact (Nat.le_mul_of_pos_left _ (show 0 < H by omega)).trans
      ((tableFillWork_le hb hH hell he hp).trans (Nat.mul_le_mul_left _ hw))
  have h6 : gateBuild ell lam C D hl ≤ 2*C*W*ell^1 := by
    apply linear_bound he
    exact (Nat.le_mul_of_pos_left _ (show 0 < H by omega)).trans
      ((gateBuild_le hH hell he hd hl C).trans (Nat.mul_le_mul_left _ hw))
  exact plus_bound (plus_bound (plus_bound (plus_bound (plus_bound h1 h2) h3) h4) h5) h6

theorem packetWork_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W) :
    packetWork n m W H ell ≤ packetFactor*W*ell^9 := by
  have h1 : m ≤ 1*W*ell^9 := linear_bound he _ (by simpa using hw)
  have h2 : tableCost m (packetCap H ell) ≤ 70*W*ell^9 := by
    apply extend_bound he (by decide : 1 ≤ 9)
    rw [pow_one]
    exact (tableCost_le hH hell (big_height hell he) _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
  have h3 : rootEnumeration n m W H ell ≤ 4*974*W*ell^9 := by
    refine (rootEnumeration_le ..).trans ?_
    exact scale_bound _ (extend_bound he (by decide : 7 ≤ 9)
      (requestCount_le hm hH hell hw (cap_domain hell he)))
  exact plus_bound (plus_bound (plus_bound h1 h2) h3) (walks_le hm hH hell he hw)

theorem band_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4)
    (hl : lam=2 ∨ lam=3) (C : ℕ) :
    band n m W H ell b lam C hl ≤ bandFactor b C*W*ell^34 := by
  have hbig := big_height hell he
  have h1 : directLoops n m W H ell ≤ 990*W*ell^34 :=
    linear_bound he _ ((Nat.le_mul_of_pos_left _ (show 0 < H^2 by positivity)).trans
      (directLoops_le hm hH hell he hw))
  have h2 := scale_bound 4 (extend_bound he (by decide : 9 ≤ 34)
    (packetWork_le hm hH hell he hw))
  have h3 := extend_bound he (by decide : 3 ≤ 34)
    (transposeWork_le hm hH hell he hw hb hp)
  have h4 := gateWork_le hm hH hell he hw hb hl C
  exact plus_bound (plus_bound (plus_bound h1 h2) h3) h4

/-- Principal explicit bound of Section 6. W need only dominate the square
root, and need not itself be O(m). Constants are independent of n,m,W,H,ell. -/
theorem total_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4)
    (hd : D+4 ≤ ell) (hl : lam=2 ∨ lam=3) (C : ℕ) :
    total n m W H ell b lam C D hl ≤ factor b C * W * ell^34 := by
  rw [total,repeatBands_eq]
  exact plus_bound (extend_bound he (by decide : 1 ≤ 34)
    (setup_le hm hH hell he hw hb hp hd hl C))
    (scale_bound _ (band_le hm hH hell he hw hb hp hl C))

end BSV2.Boundary
