import BSV2.RAMPaperBounds
import BSV2.LunaMovesFiniteAgreement

/-! The common program, including its finite-word execution contract. -/
namespace BSV2.RAM
open FiniteWords Filter Asymptotics

def FiniteTables (b K : ℕ) (T : ℕ → ℕ) (q : Cmd) : Prop :=
  TablesWithin b K T q ∧
  (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
  (∀ n (F G : ℕ → ZMod b), ∃ w : WordMemory n K, Inputs n F G (liftMem w)) ∧
  (∀ n (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K q),
    Inputs n F G (liftMem w) → ∃ tr, WordResult T q n K F G w v tr) ∧
  (∀ n (F G F' G' : ℕ → ZMod b), OnTable n F F' → OnTable n G G' →
    ∀ (w : WordMemory n K) (v : WordRegisters n K q)
      (w' : WordMemory n K) (v' : WordRegisters n K q)
      (tr : Trace (WordMemory n K)) (tr' : Trace (WordMemory n K)),
      WordResult T q n K F G w v tr → WordResult T q n K F' G' w' v' tr' →
      ∀ u ∈ quotients n, liftMem tr.out (cell 2 (key n u)) =
        liftMem tr'.out (cell 2 (key n u)))

theorem tablesWithin_finiteTables [NeZero b] (h : TablesWithin b c T q) :
    FiniteTables b (c+b+8) T q := by
  have ht := tablesWithin_word_mono h (by omega : c ≤ c+b+8)
  have hk : 3 ≤ c+b+8 := by omega
  refine ⟨ht,fun n => word_bits_bounds n (by omega),?_,?_,?_⟩
  · intro n F G
    exact finite_inputs_exist n _ hk (by omega) F G
  · intro n F G w v hw
    exact tablesWithin_word_run ht hk n F G w v hw
  · intro n F G F' G' hf hg w v w' v' tr tr' htr htr'
    exact wordResult_agree hf hg htr htr'

namespace Main

open Job Cost Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

theorem finite_classical (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd),
      FiniteTables b c T q ∧
      (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
      (fun n => (T n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n) ^ (1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,k,T,q,hq,_,ht⟩ := classical_bound hb
  have hf := tablesWithin_finiteTables hq
  exact ⟨c+b+8,k,T,q,hf,hf.2.1,ht⟩

theorem finite_uniform (hb : 2 ≤ b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd),
      FiniteTables b c T q ∧
      (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,T,q,hq,_,ht⟩ := uniform_bound hb
  have hf := tablesWithin_finiteTables hq
  exact ⟨c+b+8,T,q,hf,hf.2.1,ht⟩

end Main
end BSV2.RAM

