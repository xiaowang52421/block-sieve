import BSV2.GridRunTensor
import BSV2.LunaReachScalarStatic
import BSV2.LunaEdgesScalarRun

/-! The sparse transform on the finite instruction array, with an explicit
initial word memory and register file. -/
namespace BSV2.RAM.GridRun.Original
open BSV2.RAM.FiniteWords
open BSV2.RAM.Machine BSV2.RAM.GridRun.Job.WideJob
variable {p d : ℕ} [Fact (1 < p^(d+1))] (A : Original p d)

def ScalarResult (i : A.index) (rev : Bool) (D : Batch (A.data i))
    (q : Cmd) (P : List Instr) (K : ℕ) (R : ℝ) : Prop :=
  let z := A.job i
  tempAt z < wordSize (A.data i).n K ∧
  (∀ j o, A.output i rev j o < wordSize (A.data i).n K) ∧
  ∃ a : ℕ, ∃ v : Data (wordSize (A.data i).n K) (scalarSlots q),
    wordArrayRun P P.toArray (by simp) a
      (start P (scalarRun q (wordBits (A.data i).n K)
        (Job.WideJob.initial z (A.pull i D) K) (projectRegs q z.val.P.regs))) =
      some (stop P v) ∧ (a:ℝ) ≤ R ∧ A.correct i rev D (liftMem v.mem)

/-- One fixed finite instruction array works for all sufficiently large inputs.
The initial data and registers are the explicitly padded scalar input. -/
def ScalarAlgorithm (rev : Bool) (α : ℝ) : Prop :=
  ∃ (q : Cmd) (P : List Instr) (K B k C : ℕ), P = compile q ∧ 0<K ∧
    (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
    (∀ n, B ≤ n → StaticAt P (scalarSlots q) n K) ∧
    ∀ (i : A.index) (D : Batch (A.data i)), B ≤ (A.data i).n → Common (A.data i) rev D →
      A.ScalarResult i rev D q P K (C * A.time i α k)

theorem Algorithm.scalar {rev : Bool} {α : ℝ} (alg : A.Algorithm rev α) :
    A.ScalarAlgorithm rev α := by
  obtain ⟨q,K,B,k,C,hK,hbits,h⟩ := alg
  let P := compile q
  let B' := max B (max (romSize P) (scalarSlots q))
  have hs : Machine.slots P ≤ scalarSlots q := by
    dsimp [P,scalarSlots]
    omega
  refine ⟨q,P,K,B',k,40*C,rfl,hK,hbits,?_,?_⟩
  · intro n hn
    exact staticAt_of_large P (scalarSlots q) n K hK hs
      ((le_max_right ..).trans hn)
  · intro i D hn hd
    have hn' : B ≤ (A.data i).n := (le_max_left ..).trans hn
    obtain ⟨ht,ho,tr,hr,hv,hp,htime,hcorrect⟩ := h i D hn' hd
    have hb : 0 < wordBits (A.data i).n K := by
      unfold wordBits
      positivity
    obtain ⟨a,ha,v,he,hm⟩ := runWord_machine hb q _ _ hr
    refine ⟨ht,ho,a,v,he,?_,?_⟩
    · have ha' : (a:ℝ) ≤ 40 * (tr.ticks:ℝ) := by exact_mod_cast ha
      calc
        (a:ℝ) ≤ 40 * (tr.ticks:ℝ) := ha'
        _ ≤ 40 * (↑C * A.time i α k) :=
          mul_le_mul_of_nonneg_left htime (by norm_num)
        _ = (↑(40*C):ℝ) * A.time i α k := by push_cast; ring
    · rw [hm]
      exact hcorrect

variable [Fact p.Prime]

theorem sparse_scalar_of_shear [NeZero (p^(d+1))] (rev : Bool) {α : ℝ}
    (hl : 1/2 ≤ α) (hu : α ≤ 1) (U : Appendix.Gen.Emit.Bank.UniformShear (p^(d+1)) α) :
    A.ScalarAlgorithm rev α :=
  (A.sparse_of_shear rev hl hu U).scalar

theorem sparse_scalar_tensor (rev : Bool) {α : ℝ} (hl : 1/2 < α) (hu : α ≤ 1) :
    A.ScalarAlgorithm rev α :=
  (A.sparse_tensor rev hl hu).scalar

end BSV2.RAM.GridRun.Original

