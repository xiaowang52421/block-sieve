import BSV2.GridRunFiniteCall
import BSV2.GridRunExecution
import BSV2.LunaMovesPeakRegs

/-! Convert the checked evaluator trace to a finite register file and finite random access memory, with the same tick count. -/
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
variable [hp : Fact p.Prime]

theorem InputRun.words {z : WideJob p d b} {rev : Bool} {D : Arrays z}
    {q : Cmd} {c K : ℕ} {R : ℝ} (h : InputRun z rev D q c R)
    (hc : c ≤ K) (hK : p^(d+1) ≤ K) (ht : tempAt z < wordSize z.val.n K) :
    WordCall z rev D q K R := by
  obtain ⟨T,m,hm,he,htime⟩ := h
  let w := initial z D K
  let s := z.val.P.regs
  let y := imageOf z (compact z D)
  have hp' : (Cmd.eval y s q).peak < wordSize z.val.n K :=
    lt_of_le_of_lt hm.2.2.1 (lt_of_lt_of_le
      (Nat.sub_lt (NeZero.pos (wordSize z.val.n c)) (by decide))
      (Nat.pow_le_pow_right (by decide) (wordBits_mono z.val.n hc)))
  obtain ⟨out,run,hout⟩ := runWord_of_peak q w y s (initial_agrees z D K hK) hp' hm.2.2.2
  refine ⟨ht,⟨out,(Cmd.eval y s q).ticks,(Cmd.eval y s q).peak,true⟩,
    run,rfl,hp',?_,?_⟩
  · exact (Nat.cast_le.mpr hm.2.1).trans htime
  · exact returns_of_output he ht out fun a => (hout a).trans (congrFun hm.1 a.val)

theorem Executes.words {rev : Bool} {α : ℝ} (h : Executes b rev α) :
    WordAlgorithm b rev α := by
  obtain ⟨q,c,B,k,C,hc,Hq⟩ := h.arrays
  obtain ⟨t,_,ht⟩ := tempAt_wordSize (b:=b)
  let K := c+t+p^(d+1)
  have hK : 0<K := by unfold K; omega
  refine ⟨q,K,B,k,C,hK,fun n => word_bits_bounds n hK,?_⟩
  intro z D hn hd
  refine (Hq z D hn hd).words (by unfold K; omega) (by unfold K; omega) ?_
  exact (ht z).trans_le (Nat.pow_le_pow_right (by decide)
    (wordBits_mono z.val.n (by unfold K; omega)))

theorem kernel_words (b : Family p d) (rev : Bool) (F : Kernel (p^(d+1))) :
    WordAlgorithm b rev F.exponent := (kernel_executes b rev F).words

theorem prime_power_words (b : Family p d) (rev : Bool) {α : ℝ}
    (hl : 1/2 < α) (hu : α ≤ 1) : WordAlgorithm b rev α :=
  (prime_power_executes b rev hl hu).words

end WideJob
end

end BSV2.RAM.GridRun.Job
