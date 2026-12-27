import BSV2.BundleChunk

/-! From exact short products to every complementary divisor read
needed in the correction and the outer boxes. -/
namespace BSV2.Bundle
open Finset Mixed ArithmeticFunction RAM Radix
open Boundary (tau tau_pos)
variable {n b v P U d c i q W : ℕ}

structure Ordinary (n v : ℕ) : Prop where
  pos : 0<v
  count : tau v ≤ H n^30
  gap : 2*cardFactors v < step n

theorem ordinary_of_regular (hv : v ∈ Boundary.regular n n.sqrt W (H n) (ell n)) :
    Ordinary n v :=
  ⟨Boundary.v_pos (Boundary.mem_regular.mp hv).1,(Boundary.mem_regular.mp hv).2.1,regular_step hv⟩

def productRows (n v P : ℕ) (f g : ℕ → ZMod b) :=
  exactRow (base n) (span n P) v.divisors (weights f) (weights g) (slot n v)

def outWord (n v P U : ℕ) (f g : ℕ → ZMod b) (c : ℕ) :=
  chunkOut (base n) (span n P) b (productRows n v P f g)
    (index (axes U) (U/c)) (cardFactors (U/c))

def readBack (b n P d w : ℕ) : ZMod b :=
  (atDigit (base n) w (slot n P (P/d)) : ℕ)

theorem complement_split (h : Cut v P U) (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    v/(c*d) = U/c * (P/d) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (h.member hd hc))
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (h.member hd hc)),
    show c*d*(U/c*(P/d)) = (d*(P/d))*(c*(U/c)) by ring,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc),
    h.mul]

theorem span_le (hc : tau P ≤ cap n) : span n P ≤ slots n := Nat.mul_le_mul_left _ hc

namespace Cut
variable [NeZero b]

theorem field (h : Cut v P U) (l : Large n b) (o : Ordinary n v)
    (f g : ℕ → ZMod b) (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    readBack b n P d (outWord n v P U f g c) = dirMul f g (v/(c*d)) := by
  have hc' := dual_divisor hc
  have hd' := dual_divisor hd
  have HL : Light (base n) (safe n) v.divisors (weights f) (weights g) := l.light o.count f g
  rw [readBack,outWord,productRows,chunkOut_digit HL _ _
    _ (h.slot_low o.gap hd' hc'),← h.slot_split n hd' hc',
    coefficient_eq o.gap (h.member hd' hc'),complement_split h hd hc]

theorem clean (h : Cut v P U) (l : Large n b) (o : Ordinary n v)
    (hp : tau P ≤ cap n) (f g : ℕ → ZMod b) (c : ℕ) :
    Clean (base n) b (slots n) (outWord n v P U f g c) :=
  chunkOut_clean (l.light o.count f g) (span_pos n h.left) (span_le hp) (NeZero.pos b) _ _ _

theorem range (h : Cut v P U) (o : Ordinary n v) (hd : d ∈ v.divisors) :
    slot n v d < padded (tau U) * span n P := by
  apply (slot_lt o.gap hd).trans_le
  rw [h.tau_eq,span,← Nat.mul_assoc,Nat.mul_comm _ (tau U)]
  exact Nat.mul_le_mul_right _ (padded_ge _)

theorem root_bound (h : Cut v P U) (o : Ordinary n v) : tau U ≤ H n^30 := by
  have he := o.count
  rw [h.tau_eq] at he
  exact (Nat.le_mul_of_pos_left _ (tau_pos h.left)).trans he

end Cut
end BSV2.Bundle
