import BSV2.RAMPrimePrograms
import BSV2.LunaMovesTables

/-! End-to-end time bounds for fixed moduli. Each witness is one finite command for every input size. The stage selector and the complete preparatory and repair programs are part of its execution. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

/-- The classical driver uses only the fixed denominator four. -/
theorem quarter_word_ram (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target (1/4) n * (ell n:ℝ)^k) := by
  let : NeZero b := ⟨by omega⟩
  exact quarter_of_stages hb staged_classical

/-- The adaptive bound retains the time profile of the program, including the
computation of the stage and hence the actual denominator used by the algorithm. -/
theorem single_word_ram (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd) (j : ℕ → ℕ) (e : Expr),
      CorrectWithin b c T q ∧ Tendsto j atTop atTop ∧
      Denominator (fun n => 2*j n) e ∧ Budgeted (fun n => 2*j n) k T := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  obtain ⟨d,r,t,p,ht,hp⟩ := implements (staged_adaptive D M)
  obtain ⟨c,T,q,hq,hT⟩ := Recovery.program_of_main hb (adaptive_den D) hp ht
  exact ⟨c,max 9 r,T,q,Cost.stage D.registry.spent,adaptive D,hq,stage_to_top _,adaptive_den D,hT⟩

/-- Quantification over positive slack is inside the choice of the machine.
The same code and the same time bound handle all of the slack values. -/
theorem subpower_word_ram (hb : 2 ≤ b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T n:ℝ)) =o[atTop] goalRate ε := by
  obtain ⟨c,k,T,q,j,_,hq,hj,_,hT⟩ := single_word_ram hb
  have hd : Tendsto (fun n => 2*j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0<2)) hj
  exact ⟨c,T,q,hq,fun _ he => hT.subpower hd he⟩

end BSV2.RAM.Main
