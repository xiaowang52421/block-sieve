import BSV2.RAMEndpoint
import BSV2.LunaRateLiteral

/-! Statements in the notation of the abstract and of the main text, with no input supplied beyond the two quotient tables. The word-length bounds hold at every input size. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

/-- The classical word-RAM result, written with real logarithms. -/
theorem classical_bound (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd),
      TablesWithin b c T q ∧
      (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
      (fun n => (T n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n) ^ (1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨c,k,T,q,hq,ht⟩ := quarter_word_ram hb
  exact ⟨c,k,T,q,correctWithin_iff_tablesWithin.mp hq,
    fun n => word_bits_bounds n hq.1,ht.trans (literal_classical k)⟩

/-- The fixed-program result simultaneously in both conventions for the size. -/
theorem uniform_bound (hb : 2 ≤ b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd),
      TablesWithin b c T q ∧
      (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨c,T,q,hq,ht⟩ := subpower_word_ram hb
  exact ⟨c,T,q,correctWithin_iff_tablesWithin.mp hq,fun n => word_bits_bounds n hq.1,
    fun ε he => ⟨ht ε he,(ht ε he).trans_isBigO (goalRate_compare_rev he)⟩⟩

/-- The main theorem for each prescribed exponent. -/
theorem paper_main (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨c,T,q,hq,_,ht⟩ := uniform_bound hb
  exact ⟨c,T,q,hq,(ht ε he).2.isBigO⟩

end BSV2.RAM.Main
