import BSV2.AppendixScaleFactoryStandard

/-! The uniform shear hypothesis in a fixed RAM calling convention. One generator is supplied for all widths. The tape contains two source addresses and two scalar coefficients per linear gate, then the references for all outputs. No array of circuits is part of the input. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} {t v K k a B L d n S : ℕ} {m s w : Mem}

structure UniformShear (b : ℕ) [NeZero b] (α : ℝ) where
  factor : ℕ
  tag : ℕ
  degree : ℕ
  body : Cmd
  table : ∀ k, ShearTable (ZMod b) k
  small : tag ≤ factor
  good : ∀ k, (table k).Good (shearPower k)
  count : ∀ k, ((table k).count : ℝ) ≤ factor*(2:ℝ)^k*((k:ℝ)+1)^α
  generate : ∀ t k m s, ∃ w,
    Cmd.Runs m (args s t factor k tag) (((t+2)*(factor+k+2)*2^k)^degree)
      (steps factor k degree) w body ∧
    Keeps t (steps factor k degree) m w ∧
    Stored (digitEquiv b).symm (cubeCode k) (cubeCode k) (table k) w t (span factor k)

namespace UniformShear
variable (U : UniformShear b α)

def bankWords (K : ℕ) := size U.factor K + steps U.factor K U.degree

def Present (t K k : ℕ) (m : Mem) :=
  Stored (digitEquiv b).symm (cubeCode k) (cubeCode k) (U.table k) m
    (address t U.factor K k) (span U.factor k)

def Pages (t K : ℕ) (m : Mem) := ∀ k ≤ K, U.Present t K k m

def Ready (t K : ℕ) (m : Mem) := m t = K ∧ U.Pages (t+1) K m

end UniformShear

end BSV2.Appendix.Gen.Emit.Bank
