import BSV2.RAMEmitWrite
import BSV2.LunaSpacePrepare

/-! Every reached frontier has a separate bitmap. Computing the next one preserves the complete earlier prefix and all data below its base. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {rev : Bool} {base i j : ℕ} {v₀ : Mem}

def flagRow (z : WideJob p d b) (base i : ℕ) := base + i * points z

theorem flagRow_zero (z : WideJob p d b) (base : ℕ) : flagRow z base 0 = base := by
  simp [flagRow]

theorem flagRow_next (z : WideJob p d b) (base i : ℕ) :
    flagRow z base (i+1) = flagRow z base i + points z := by
  simp [flagRow,Nat.add_mul,Nat.add_assoc]

theorem flagRow_le (z : WideJob p d b) (base : ℕ) {i k : ℕ} (h : i ≤ k) :
    flagRow z base i ≤ flagRow z base k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def FlagRows (z : WideJob p d b) (rev : Bool) (j base i : ℕ) (w : Mem) :=
  ∀ k ≤ i, Flags w (flagRow z base k) ((frontier z rev j k).map (code z).toEmbedding)

theorem FlagRows.next (h : FlagRows z rev j base i m)
    (step : MarkingSet z (flagRow z base (i+1)) (flagRow z base (i+2))
      (frontier z rev j (i+1)) m w) :
    FlagRows z rev j base (i+1) w := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | lt
  · exact step.2
  have hs : flagRow z base k + points z ≤ flagRow z base (i+1) :=
    (flagRow_next z base k).symm.le.trans (flagRow_le z base lt)
  exact flags_commit (h k (Nat.le_of_lt_succ lt))
    (hs.trans (flagRow_le z base (Nat.le_succ _))) (.inl hs) step.1

theorem flagRow_above (step : Commit (flagRow z base (i+2))
    (flagRow z base (i+1)) (points z) m w) : Above base m w := by
  obtain ⟨_,h⟩ := step.stay (flagRow_le z base (Nat.le_succ _))
  exact Above.of_keeps h (Nat.le_add_right ..)

end WideJob
end

end BSV2.RAM.Main.Job
