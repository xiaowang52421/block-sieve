import BSV2.LunaMovesPeakExpr
import BSV2.LunaSpaceFiniteCmd

/-! The same low-register argument for complete commands. -/
namespace BSV2.RAM.FiniteWords
open Trace

theorem cmd_low_ext (q : Cmd) {B : ℕ} :
    ∀ m s t, LowRegs B s t → (Cmd.eval m s q).peak ≤ B → Cmd.eval m s q = Cmd.eval m t q := by
  induction q with
  | skip => intro m s t h hb; rfl
  | store a b =>
    intro m s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Expr.eval m s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    simp only [Cmd.eval,expr_low_ext a m s t h ha,expr_low_ext b m s t h hc]
  | seq a b ia ib =>
    intro m s t h hb
    have ha : (Cmd.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Cmd.eval (Cmd.eval m s a).out s b).peak ≤ B := (le_max_right _ _).trans hb
    simp only [Cmd.eval]
    rw [← ia m s t h ha]
    apply bind_ext
    exact ib _ s t h hc
  | branch a b c ib ic =>
    intro m s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    rw [Cmd.eval,Cmd.eval,← expr_low_ext a m s t h ha]
    by_cases hz : (Expr.eval m s a).out = 0
    · have hc : (Cmd.eval m s c).peak ≤ B := by
        simp only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_true] at hb
        omega
      apply bind_ext
      simp only [hz,ite_true,Trace.bind,Trace.pay,← ic m s t h hc]
    · have hc : (Cmd.eval m s b).peak ≤ B := by
        simp only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      apply bind_ext
      simp only [hz,ite_false,Trace.bind,Trace.pay,← ib m s t h hc]
  | save a b ib =>
    intro m s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Cmd.eval m (push s (Expr.eval m s a).out) b).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    rw [Cmd.eval,Cmd.eval,← expr_low_ext a m s t h ha]
    apply bind_ext
    simp only [Trace.bind,Trace.pay,← ib m _ _ (h.push _) hc]
  | repeatN a b ib =>
    intro m s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hl : (loop (fun i v => Cmd.eval v (push s i) b) m (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans hb
    have he := loop_ext (fun i v hv => ib v _ _ (h.push i) hv) _ hl
    rw [Cmd.eval,Cmd.eval,← expr_low_ext a m s t h ha]
    apply bind_ext
    exact he

end BSV2.RAM.FiniteWords
