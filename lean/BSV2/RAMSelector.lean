import BSV2.RAMPaperBounds

/-! Retain the actual selector in the program syntax, including the finite fallback. The cut-off, the word factor, and the time function precede the universal slack quantifier. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

/-- The selected stage is used inside the fixed program and is charged. -/
theorem selected_word_ram (hb : 2 ≤ b) :
    ∃ (N c k : ℕ) (T j : ℕ → ℕ) (e : Expr) (p : Cmd),
      Denominator (fun n => 2*j n) e ∧ Tendsto j atTop atTop ∧
      TablesWithin b c T (guarded N b (Recovery.assemble e b p)) ∧
      Budgeted (fun n => 2*j n) k T ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T n:ℝ)) =o[atTop] goalRate ε := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  obtain ⟨d,r,t,p,ht,hp⟩ := implements (staged_adaptive D M)
  have ha := adaptive_den D
  obtain ⟨N,hN⟩ := (Recovery.assemble_ok hb ha hp).complete
  have cost : Budgeted (den D.registry.spent) (max 9 r)
      (guardTime N (Recovery.total (den D.registry.spent) t)) := by
    refine ((Recovery.overhead_ok ha).add ht).mono ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [guardTime,ite_eq_right (not_lt.mpr hn)]
    unfold Recovery.overhead Recovery.total
    omega
  exact ⟨N,_,_,_,Cost.stage D.registry.spent,adaptive D,p,ha,stage_to_top _,
    correctWithin_iff_tablesWithin.mp hN,cost,fun _ he => cost.subpower (den_to_top _) he⟩

end BSV2.RAM.Main
