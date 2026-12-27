import BSV2.RAMNearAdaptive
import BSV2.RAMNearSum

/-! One actual finite program for every positive slack above one quarter.
This does not give the endpoint with only powers of the iterated logarithm. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

theorem uniform (hb : 2≤b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧ Fits T := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨d,T,p,hT,H⟩ := main (b:=b) components
  have h : Denominator four (.lit 4) := quarter_den
  obtain ⟨N,hN⟩ := (Recovery.assemble_ok hb h H).complete
  refine ⟨_,_,_,hN,((of_budget (Recovery.overhead_ok h)).add hT).mono ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]
  unfold Recovery.overhead Recovery.total
  omega

theorem quarter_plus (hb : 2≤b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      ∀ ε : ℝ, 0<ε → (fun n => (T n:ℝ)) =o[atTop] goalRate (1/4+ε) := by
  obtain ⟨c,T,q,ok,h⟩ := uniform hb
  exact ⟨c,T,q,ok,fun _ he => h.strict he⟩

end

end BSV2.RAM.Main.Near
