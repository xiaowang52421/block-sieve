import BSV2.GridRunFrame
import BSV2.ShearPayment
import BSV2.ShearSound
import BSV2.LunaSectionGenericWords
import BSV2.LunaRateGenericMode
import BSV2.LunaSpaceGenericPlacement
import BSV2.LunaSpaceGenericBounds

/-! A fixed prime-power shear generator for a family of local programs. Its exponent is independent of the input length and does not encode a resolution. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

structure Kernel (b : ℕ) where
  nz : NeZero b
  exponent : ℝ
  lower : 1/2 ≤ exponent
  upper : exponent ≤ 1
  source : @Bank.UniformShear b nz exponent

namespace Kernel
variable {b : ℕ} (F : Kernel b)

def alpha (_ : ℕ) := F.exponent
theorem nonneg (n : ℕ) : 0 ≤ F.alpha n := (by norm_num : (0:ℝ) ≤ 1/2).trans F.lower

variable [NeZero b]

/-- The cost of all pages up to the width of a grid, prior to amplification by
the number of packed copies. -/
def price (N : ℕ) := F.source.prepTime (Nat.log 2 N)
def words (N : ℕ) := 1+F.source.bankWords (Nat.log 2 N)
def cache (N : ℕ) := 3*Bank.size F.source.factor (Nat.log 2 N)
def plan (t N : ℕ) := F.source.plan t (Nat.log 2 N)
def degree (c : ℕ) := max (8*GenericSpace.q b (2*c+6)) ((c+2)*F.source.genericWordDegree)

omit [NeZero b]

theorem sound (t N : ℕ) : (F.plan t N).Sound := by
  let : NeZero b := F.nz
  exact F.source.sound _ _

theorem bounds {t N : ℕ} {m : Mem} {R : ℕ} (hm : (F.plan t N).ready m)
    (hR : F.cache N ≤ R) :
    Grid.Clock.capacity (F.plan t N) N R := by
  let : NeZero b := F.nz
  intro i hi
  obtain ⟨h₁,h₂⟩ := F.source.capacity (t:=t) (K:=Nat.log 2 N) hm (N:=N) le_rfl i hi
  exact ⟨h₁,h₂.trans hR⟩

end Kernel

namespace Job
variable {p d : ℕ} {b : Family p d}

def chargeExponent (b : Family p d) := b.D+97+1

namespace WideJob
def heightJ (z : WideJob p d b) (_ : ℕ) := z.val.P.h
theorem heightJ_le (z : WideJob p d b) (j : ℕ) : heightJ z j ≤ H z.val.n := z.val.size.height

end WideJob
end Job

end

end BSV2.RAM.GridRun
