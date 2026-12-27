import BSV2.LunaMovesDirectoryTrace

/-! Early exit is charged for the tests actually performed. -/
namespace BSV2.RAM.Directory
open Trace
variable {B P F : ℕ} {f g : ℕ → Trace ℕ}

theorem scaled_seek
    (step : ∀ i, (f i).peak ≤ B → (f i).valid = true →
      Good P ((f i).ticks*F) (f i).out (g i))
    (hBP : B ≤ P) (hF : 0 < F) (i k : ℕ)
    (hb : (seek f i k).peak ≤ B) (hv : (seek f i k).valid = true) :
    Good P ((seek f i k).ticks*F) (seek f i k).out (seek g i k) := by
  induction k generalizing i with
  | zero => exact scaled_pay i 1 i (hb.trans hBP) hF
  | succ k ih =>
    have hi : i ≤ B := (le_max_left _ _).trans hb
    have hf : (f i).peak ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    have hv' : (f i).valid = true := by
      simp only [seek,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] at hv
      exact hv.1
    simp only [seek]
    refine scaled_bind (scaled_pay () 1 i (hi.trans hBP) hF) ?_
    refine scaled_bind (step i hf hv') ?_
    by_cases hz : (f i).out = 0
    · simp only [hz,ite_true]
      exact scaled_pay i 1 i (hi.trans hBP) hF
    · have hn : (seek f (i+1) k).peak ≤ B := by
        simp only [seek,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      have hvn : (seek f (i+1) k).valid = true := by
        simpa only [seek,Trace.bind,Trace.pay,hz,ite_false,Bool.true_and,
          Bool.and_true,hv'] using hv
      simp only [hz,ite_false]
      have hp : i+1 ≤ B := by
        simp only [seek,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      exact scaled_bind (scaled_pay () 2 (i+1) (hp.trans hBP) hF) (ih (i+1) hn hvn)

end BSV2.RAM.Directory
