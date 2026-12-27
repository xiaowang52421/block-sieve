import BSV2.GridRunLogical
import BSV2.LunaMovesGridRangeImage
import BSV2.LunaReachGridAddressWord

/-! A finite input, register file and output trace. The program can access every input and output word without address wrapping. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

open FiniteWords

def initial (z : WideJob p d b) (D : Arrays z) (K : ℕ) : WordMemory z.val.n K :=
  projectMem (imageOf z (compact z D))

def WordCall (z : WideJob p d b) (rev : Bool) (D : Arrays z) (q : Cmd) (K : ℕ) (R : ℝ) : Prop :=
  tempAt z < wordSize z.val.n K ∧
  ∃ tr : Trace (WordMemory z.val.n K),
    runWord q (initial z D K) (projectRegs q z.val.P.regs) = some tr ∧
    tr.valid = true ∧ tr.peak < wordSize z.val.n K ∧ (tr.ticks:ℝ) ≤ R ∧
    returns z rev D (liftMem tr.out)

def WordAlgorithm (b : Family p d) (rev : Bool) (α : ℝ) : Prop :=
  ∃ (q : Cmd) (K B k C : ℕ), 0<K ∧
    (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
    ∀ (z : WideJob p d b) (D : Arrays z), B ≤ z.val.n → supported z rev D →
      WordCall z rev D q K (C * paperTime α k z)

theorem initial_agrees [Fact p.Prime] (z : WideJob p d b) (D : Arrays z) (K : ℕ)
    (hK : p^(d+1) ≤ K) :
    Agree (wordSize z.val.n K-1) (imageOf z (compact z D)) (liftMem (initial z D K)) := by
  intro a ha
  have h := NeZero.pos (wordSize z.val.n K)
  exact (lift_project_at _ (by omega : a < wordSize z.val.n K)
    (image_lt_word_of_le z _ a K hK)).symm

theorem returns_of_output {z : WideJob p d b} {rev : Bool} {D : Arrays z} {m : Mem} {K : ℕ}
    (h : returns z rev D m) (ht : tempAt z < wordSize z.val.n K)
    (w : WordMemory z.val.n K) (hw : ∀ a : Fin (wordSize z.val.n K), (w a).val = m a.val) :
    returns z rev D (liftMem w) := by
  intro i o ho a
  have hb : resultSlot rev < 8 := by cases rev <;> decide
  let j : Fin (wordSize z.val.n K) :=
    ⟨wordAddress z (resultSlot rev) i o,wordAddress_lt_wordSize z hb ht i o⟩
  have he : liftMem w (wordAddress z (resultSlot rev) i o) =
      m (wordAddress z (resultSlot rev) i o) := (liftMem_at w j).trans (hw j)
  rw [he]
  exact h i o ho a

end WideJob
end

end BSV2.RAM.GridRun.Job
