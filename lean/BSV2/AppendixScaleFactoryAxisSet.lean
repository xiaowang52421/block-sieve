import BSV2.AppendixScaleFactoryPadded

/-! Selection of one contiguous axis segment or its complement. All
gate bits and all layout entries are executed, including the empty set
obtained from the complement of the entire interval. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}

inductive Slice where
  | entire (complement : Bool)
  | restricted

namespace Slice

def axes (J : Finset (Fin G)) : Slice → Finset (Fin G)
  | .entire false => J
  | .entire true => Jᶜ
  | .restricted => Jᶜ

def sites (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) : Slice → Finset (Address I)
  | .entire _ => univ
  | .restricted => hits w J ell

omit [∀ i, DecidableEq (I i)] in
theorem closed (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (mode : Slice) :
    Whole (mode.axes J) (mode.sites w J ell) := by
  cases mode with
  | entire _ => exact whole_univ _
  | restricted => exact whole_hits w J ell

def allMask (flip : Bool) := Cmd.seq
  (.call [reg 12,reg 16,reg 28,reg 29] (Grid.Score.markCode flip))
  (.call [reg 18,reg 14] Grid.Sweep.ones)

def selectCode : Slice → Cmd
  | .entire flip => allMask flip
  | .restricted => select

theorem allMask_time (G F N : ℕ) :
    8+(3+G*15)+(4+Grid.Sweep.onesTime N)≤24+Grid.Clock.Mirror.scanTime G F N := by
  unfold Grid.Sweep.onesTime Grid.Clock.Mirror.scanTime Grid.Score.selectTime
    Grid.Score.gateTime Grid.Score.hitTime
  have hx := Nat.mul_le_mul_left N (show 8≤13+G*87+7 by omega)
  omega

theorem interval_all (G : ℕ) : chunk G G 0 = univ := by
  ext i
  simp [chunk]

theorem axes_all (G : ℕ) : (entire false).axes (chunk G G 0) = univ :=
  interval_all G

theorem axes_empty (G : ℕ) : (entire true).axes (chunk G G 0) = ∅ := by
  simp [axes,interval_all]

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

