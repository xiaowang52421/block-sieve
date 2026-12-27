import BSV2.LunaScaleVDenseLedgerFull
import BSV2.ListedGridTick
import BSV2.LunaRateVDensePoly

/-! Gate counts for a listed dense tick. -/
namespace BSV2.RAM.Gen.ListedGrid
open BSV2.Appendix.Gen.Emit BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit.Bank BSV2.Appendix.Gen.Emit.Grid SparseCount
open BSV2.ShortCost Finset
noncomputable section
variable {b G : ℕ} [NeZero b] {α : ℝ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {E : Type}

def shearSize (U : UniformShear b α) (e : ℕ) (C : Radix.Letters I) (Q : Pairs I) : ℕ :=
  e * (Listed.globalTable Q (LedgerView.tagAt (Layout.full C Q)) U.table).count

def tickSize (U : UniformShear b α) (e : ℕ) (C : Radix.Letters I)
    (T : ∀ i, Sync.Tick E (I i)) : ℕ :=
  total I * rowCount e + shearSize U e C (Clock.pairs (fun i => (T i).combine))

theorem shearSize_bound (U : UniformShear b α) (ha : 0 ≤ α)
    (e : ℕ) (C : Radix.Letters I) (Q : Pairs I) :
    (shearSize U e C Q : ℝ) ≤ (total I : ℝ)*e*((G:ℝ)+1)^α*U.factor := by
  have h := LedgerView.full_lift_bound (e:=e) U ha C Q
  simpa only [shearSize,Layout.V,Layout.full,card_univ,BSV2.Appendix.Gen.Emit.Grid.total,Nat.cast_mul,mul_assoc,
    mul_comm,mul_left_comm] using h

theorem tickSize_bound (U : UniformShear b α) (ha : 0 ≤ α)
    (e : ℕ) (C : Radix.Letters I) (T : ∀ i, Sync.Tick E (I i)) :
    (tickSize U e C T : ℝ) ≤
      (total I : ℝ)*e*((G:ℝ)+1)^α*(U.factor+2^104*(bits e:ℝ)^34) := by
  have hq : 1 ≤ ((G:ℝ)+1)^α := Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 G) ha
  have hr : (rowCount e : ℝ) ≤ (2:ℝ)^104*e*(bits e:ℝ)^34 := by
    exact_mod_cast gate_reduce_le e
  have hs := shearSize_bound U ha e C (Clock.pairs (fun i => (T i).combine))
  unfold tickSize
  push_cast
  calc
    _ ≤ (total I : ℝ)*((2:ℝ)^104*e*(bits e:ℝ)^34) +
        (total I : ℝ)*e*((G:ℝ)+1)^α*U.factor :=
      add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) hs
    _ ≤ _ := by
      have hp : 0 ≤ (total I : ℝ)*e*((2:ℝ)^104*(bits e:ℝ)^34) := by positivity
      have := mul_le_mul_of_nonneg_left hq hp
      nlinarith only [this]

def ticksSize (U : UniformShear b α) (e : ℕ) (C : Radix.Letters I)
    (T : ℕ → ∀ i, Sync.Tick E (I i)) (n : ℕ) :=
  ∑ j ∈ range n, tickSize U e C (T j)

theorem ticksSize_bound (U : UniformShear b α) (ha : 0 ≤ α)
    (e : ℕ) (C : Radix.Letters I) (T : ℕ → ∀ i, Sync.Tick E (I i)) (n : ℕ) :
    (ticksSize U e C T n : ℝ) ≤
      n*(total I : ℝ)*e*((G:ℝ)+1)^α*(U.factor+2^104*(bits e:ℝ)^34) := by
  unfold ticksSize
  push_cast
  calc
    _ ≤ ∑ _ ∈ range n, (total I : ℝ)*e*((G:ℝ)+1)^α*
          (U.factor+2^104*(bits e:ℝ)^34) := by
      exact sum_le_sum (fun j _ => tickSize_bound U ha e C (T j))
    _ = _ := by simp; ring

end
end BSV2.RAM.Gen.ListedGrid

