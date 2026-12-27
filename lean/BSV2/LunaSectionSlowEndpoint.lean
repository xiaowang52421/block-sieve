import BSV2.RAMPrimePrograms
import BSV2.LunaSectionSlowStage

/-! The bounded search with an explicit exponential counter in each actual
verifier gives the same end-to-end guarantee and a slow stage index. -/
namespace BSV2.RAM.Main
open Job Cost Filter Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

theorem slow_word_ram (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd) (j : ℕ → ℕ) (e : Expr),
      CorrectWithin b c T q ∧ Tendsto j atTop atTop ∧
      Denominator (fun n => 2*j n) e ∧ Budgeted (fun n => 2*j n) k T ∧
      (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      (∀ᶠ n in atTop, j n ≤ Nat.log 2 (ell n)) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  let i : Part b := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  obtain ⟨d,r,t,c,ht,hp'⟩ := implements (staged_adaptive D.slow M)
  obtain ⟨k,T,q,hq,hT⟩ := Recovery.program_of_main hb (adaptive_den D.slow) hp' ht
  exact ⟨k,max 9 r,T,q,Cost.stage D.slow.registry.spent,adaptive D.slow,
    hq,stage_to_top _,adaptive_den D.slow,hT,D.stage_pow_le i,D.stage_le_log i⟩

end BSV2.RAM.Main
