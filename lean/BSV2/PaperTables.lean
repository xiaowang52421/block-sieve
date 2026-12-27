import BSV2.PaperModel
import BSV2.LunaReachPaperTables
import BSV2.LunaEdgesPrimitiveChange

/-! The machine contract is unchanged if the input space is defined by arbitrary quotient tables instead of prefix sums. The lower bound follows directly for every solution of either contract. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

theorem inputs_equivalent {xs : List ℕ} :
    SolvesAt b K R P n xs ↔ TableSolvesAt b K R P n xs := by
  refine ⟨SolvesAt.tables,fun h => ?_⟩
  unfold TableSolvesAt at h
  rw [tableTimes_eq_times,tableTime_eq_time] at h
  refine ⟨h.1,fun f g => ?_⟩
  obtain ⟨⟨w,hw,hwf,hwg⟩,hu⟩ := h.2 (pref f) (pref g)
  refine ⟨⟨w,hw,hwf,hwg⟩,fun u hl hfg => ?_⟩
  obtain ⟨t,ht,v,hv,ho,he⟩ := hu u hl hfg.1 hfg.2
  have hc : OnTable n (tableConvolution n (pref f) (pref g)) (goal f g) := by
    intro q hq
    rw [tableConvolution_eq (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hq,pref_dir]
  exact ⟨t,ht,v,hv,(stored_iff_onTable hc).mp ho,he⟩

theorem tables_iff :
    Solves b K R P ↔ Fixed K R P ∧ ∀ n, TableSolvesAt b K R P n [n] :=
  ⟨Solves.tables,fun h => ⟨h.1,fun n => inputs_equivalent.mpr (h.2 n)⟩⟩

theorem output_words (hb : 2 ≤ b) (h : Fixed K R P ∧ ∀ n, TableSolvesAt b K R P n [n])
    (n : ℕ) : 2*n.sqrt-1 ≤ (quotients n).card ∧
      (quotients n).card ≤ tableTime b K R P n [n] := by
  rw [← worstTime_eq_tableTime]
  exact ⟨(slots_lower n).trans_eq (slots_card n),(tables_iff.mpr h).output_lower hb n⟩

end BSV2.Paper
