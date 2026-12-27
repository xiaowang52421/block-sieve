import BSV2.GridRunUnpack

/-! The sparse tensor theorem on arbitrary axes, a list of local instructions and the given support. A single finite word program is fixed before the varying input. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

open Job Job.WideJob SparseCount Tensor.Padding
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open Tensor (Piece pieces1)
variable {p d : ℕ}
open FiniteWords

namespace Original
variable [Fact (1 < p^(d+1))] (A : Original p d)

def Result (i : A.index) (rev : Bool) (D : Batch (A.data i)) (q : Cmd)
    (K : ℕ) (R : ℝ) : Prop :=
  let z := A.job i
  tempAt z < wordSize (A.data i).n K ∧
  (∀ j o, A.output i rev j o < wordSize (A.data i).n K) ∧
  ∃ tr : Trace (WordMemory (A.data i).n K),
    runWord q (Job.WideJob.initial z (A.pull i D) K) (projectRegs q z.val.P.regs) = some tr ∧
    tr.valid = true ∧ tr.peak < wordSize (A.data i).n K ∧ (tr.ticks:ℝ) ≤ R ∧
    A.correct i rev D (liftMem tr.out)

theorem result (i : A.index) {rev : Bool} {D : Batch (A.data i)} {q : Cmd}
    {K : ℕ} {R : ℝ} (h : WordCall (A.job i) rev (A.pull i D) q K R) :
    A.Result i rev D q K R := by
  obtain ⟨ht,tr,he,hv,hp,hr,hout⟩ := h
  refine ⟨ht,?_,tr,he,hv,hp,hr,A.correct_of_returns i hout⟩
  intro j o
  exact wordAddress_lt_wordSize (A.job i) (show resultSlot rev < 8 by cases rev <;> decide)
    ht j (A.liftSite i o)

def Algorithm (rev : Bool) (α : ℝ) : Prop :=
  ∃ (q : Cmd) (K B k C : ℕ), 0<K ∧
    (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
    ∀ (i : A.index) (D : Batch (A.data i)), B ≤ (A.data i).n → Common (A.data i) rev D →
      A.Result i rev D q K (C * A.time i α k)

theorem unpad {rev : Bool} {α : ℝ} (alg : WordAlgorithm A.family rev α) :
    A.Algorithm rev α := by
  obtain ⟨q,K,B,k,C,hK,bits,h⟩ := alg
  refine ⟨q,K,B,k,C,hK,bits,?_⟩
  intro i D hn hd
  rw [← A.original_time]
  exact A.result i (h (A.job i) (A.pull i D) hn (A.pull_supported i hd))

variable [Fact p.Prime]

theorem sparse_of_kernel (rev : Bool) (F : Kernel (p^(d+1))) :
    A.Algorithm rev F.exponent :=
  A.unpad (kernel_words _ rev F)

theorem sparse_of_shear [NeZero (p^(d+1))] (rev : Bool) {α : ℝ}
    (hl : 1/2 ≤ α) (hu : α ≤ 1) (U : Bank.UniformShear (p^(d+1)) α) :
    A.Algorithm rev α :=
  A.unpad (shear_executes _ rev hl hu U).words

theorem sparse_tensor (rev : Bool) {α : ℝ} (hl : 1/2 < α) (hu : α ≤ 1) :
    A.Algorithm rev α :=
  A.unpad (prime_power_words _ rev hl hu)

end Original

end

end BSV2.RAM.GridRun
