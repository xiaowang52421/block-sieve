import BSV2.AppendixProductFrequencyRun

/-! Uniform costs in the actual number Q*U of input words per
operand. The constants have no dependence on the extension, rank,
number of frequencies or choice of a local circuit. -/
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


def stageCoeff (b : ℕ) := 300+2*extCoeff b
def charge (b : ℕ) := 80+6*3^32*stageCoeff b

theorem short_monotone (b : ℕ) (hu : 0<U) (hq : 0<Q) :
    (2*Q)*reduceTime b U ≤ extCoeff b*span Q U*(bits (span Q U))^32 := by
  have h₀ : reduceTime b U≤extTime b U := by unfold extTime extBase;omega
  have h₁ := h₀.trans (ext_bound b hu)
  have h₂ : U≤span Q U := by rw [span_eq];have := Nat.le_mul_of_pos_left U hq;omega
  have h₃ := Nat.pow_le_pow_left (bits_mono h₂) 32
  calc
    _ ≤ (2*Q)*(extCoeff b*U*(bits (span Q U))^32) :=
      Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ h₃))
    _ = _ := by rw [span_eq];ring

theorem stage_bound (b : ℕ) (hu : 0<U) (hq : 0<Q) :
    stageTime b Q U ≤ stageCoeff b*span Q U*(bits (span Q U))^32 := by
  have hn := span_pos hq hu
  have h₁ := short_monotone b hu hq
  have h₂ : adjointTime b (span Q U)+coefficient b*span Q U*(bits (span Q U))^32 ≤
      extCoeff b*span Q U*(bits (span Q U))^32 := by
    refine le_trans ?_ (ext_bound b hn)
    unfold extTime extBase
    omega
  have h₃ := Nat.le_mul_of_pos_right (span Q U)
    (Nat.pow_pos (n:=32) (bits_pos (span Q U)))
  have h₄ : 2*Q≤span Q U := by rw [span_eq];have := Nat.le_mul_of_pos_right Q hu;omega
  have h₅ : Q*U≤span Q U := by rw [span_eq];omega
  unfold stageTime stageCoeff insertTime extractTime gridTime
  change 80+2*(9+span Q U*32)+_+_+_+_≤_
  nlinarith only [hn,h₁,h₂,h₃,h₄,h₅]

theorem ticks_bound (b : ℕ) (hu : 0<U) (hq : 0<Q) :
    ticks b Q U ≤ charge b*(Q*U)*(bits (Q*U))^32 := by
  have hn := Nat.mul_pos hq hu
  have h₁ := stage_bound b hu hq
  have h₂ := stage_bound b hu (show 0<2*Q by omega)
  rw [double_span,span_eq] at h₂
  rw [span_eq] at h₁
  have h₃ := bits_pos (Q*U)
  have h₄ : bits (2*(Q*U))≤3*bits (Q*U) := by rw [bits_double hn];omega
  have h₅ : bits (2*(2*(Q*U)))≤3*bits (Q*U) := by
    rw [bits_double (by omega),bits_double hn]
    omega
  have h₆ := h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ 32))
  have h₇ := h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ 32))
  have h₈ := Nat.le_mul_of_pos_right (Q*U) (Nat.pow_pos (n:=32) h₃)
  rw [mul_pow] at h₆ h₇
  unfold ticks charge
  nlinarith only [hn,h₆,h₇,h₈]

theorem space_bound (hq : 0<Q) : space Q U ≤ 623*(Q*U)^2 := by
  rw [space_eq,span_eq,reduceSize,pairSize]
  have h₁ := Nat.le_mul_of_pos_left U hq
  have h₂ := Nat.pow_le_pow_left h₁ 2
  have h₃ := Nat.le_self_pow (show 2≠0 by decide) (Q*U)
  nlinarith only [h₁,h₂,h₃,Nat.zero_le U]

end BSV2.Appendix.Product.Machine.Freq
