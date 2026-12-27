import BSV2.LunaReachScalarAlgorithm
import BSV2.UnitStepExact

/-! The sparse scalar program on the unit-step machine. Both executions use
the same physical input and final word memory. -/
namespace BSV2.RAM.Machine

open FiniteWords

theorem Stops.unit {bits R : ℕ} {P : List Instr} {w v : Data (2^bits) R}
    {a : ℕ} (h : Stops P w v a) (hw : 5 < 2^bits) :
    ∃ c, UnitStep.StopsAfter P w v c ∧ a ≤ c ∧ c ≤ 4*a := by
  obtain ⟨c,hc,hl,hu⟩ := h.measured
  exact ⟨c,UnitStep.measured_stop hw hc,hl,hu⟩

end BSV2.RAM.Machine

namespace BSV2.RAM.GridRun.Original

open BSV2.RAM.FiniteWords
open BSV2.RAM.Machine BSV2.RAM.GridRun.Job.WideJob
variable {p d : ℕ} [Fact (1 < p^(d+1))] (A : Original p d)

def UnitScalarResult (i : A.index) (rev : Bool) (D : Batch (A.data i))
    (q : Cmd) (P : List Instr) (K : ℕ) (R : ℝ) : Prop :=
  let z := A.job i
  let w := scalarRun q (wordBits (A.data i).n K)
    (Job.WideJob.initial z (A.pull i D) K) (projectRegs q z.val.P.regs)
  tempAt z < wordSize (A.data i).n K ∧
  (∀ j o, A.output i rev j o < wordSize (A.data i).n K) ∧
  ∃ a c : ℕ, ∃ v : Data (wordSize (A.data i).n K) (scalarSlots q),
    Stops P w v a ∧ UnitStep.StopsAfter P w v c ∧
    a ≤ c ∧ c ≤ 4*a ∧ (a:ℝ) ≤ R ∧ (c:ℝ) ≤ 4*R ∧
    A.correct i rev D (liftMem v.mem)

/-- A single program for each direction, with literal unit-step execution. -/
def UnitScalarAlgorithm (rev : Bool) (α : ℝ) : Prop :=
  ∃ (q : Cmd) (P : List Instr) (K B k C : ℕ), P = compile q ∧ 0<K ∧
    (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
    (∀ n, B ≤ n → StaticAt P (scalarSlots q) n K) ∧
    ∀ (i : A.index) (D : Batch (A.data i)), B ≤ (A.data i).n → Common (A.data i) rev D →
      A.UnitScalarResult i rev D q P K (C * A.time i α k)

theorem ScalarAlgorithm.unit {rev : Bool} {α : ℝ} (h : A.ScalarAlgorithm rev α) :
    A.UnitScalarAlgorithm rev α := by
  obtain ⟨q,P,K,B,k,C,hP,hK,hbits,hstatic,h⟩ := h
  let B' := max B 5
  refine ⟨q,P,K,B',k,C,hP,hK,hbits,?_,?_⟩
  · intro n hn
    exact hstatic n ((le_max_left ..).trans hn)
  · intro i D hn hd
    have hn' : B ≤ (A.data i).n := (le_max_left ..).trans hn
    have hw : 5 < 2^(wordBits (A.data i).n K) :=
      ((le_max_right B 5).trans hn).trans_lt (input_lt_word _ _ hK)
    obtain ⟨ht,ho,a,v,he,ha,hcorrect⟩ := h i D hn' hd
    obtain ⟨c,hc,hl,hu⟩ := (show Stops P _ v a from he).unit hw
    have hc' : (c:ℝ) ≤ 4*(a:ℝ) := by exact_mod_cast hu
    exact ⟨ht,ho,a,c,v,he,hc,hl,hu,ha,
      hc'.trans (mul_le_mul_of_nonneg_left ha (by norm_num)),hcorrect⟩

end BSV2.RAM.GridRun.Original
