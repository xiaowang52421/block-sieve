import BSV2.LunaSpaceFiniteExpr

/-! Register agreement is needed only for values read by the first trace. -/
namespace BSV2.RAM.FiniteWords
open Trace
variable {B : ℕ} {s t : Mem}

def LowRegs (B : ℕ) (s t : Mem) := ∀ i, s i ≤ B → s i = t i

theorem LowRegs.push (h : LowRegs B s t) (v : ℕ) :
    LowRegs B (BSV2.RAM.push s v) (BSV2.RAM.push t v) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i hi

theorem expr_low_ext (e : Expr) (m : Mem) {B : ℕ} :
    ∀ s t, LowRegs B s t → (Expr.eval m s e).peak ≤ B → Expr.eval m s e = Expr.eval m t e := by
  induction e with
  | lit => intro s t h hb; rfl
  | reg i =>
    intro s t h hb
    have hi : s i ≤ B := hb
    simp only [Expr.eval,h i hi]
  | load a ih =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    simp only [Expr.eval,← ih s t h ha]
  | op o a b ia ib =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Expr.eval m s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    simp only [Expr.eval,← ia s t h ha,← ib s t h hc]
  | branch a b c ia ib ic =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    rw [Expr.eval,Expr.eval,← ia s t h ha]
    by_cases hz : (Expr.eval m s a).out = 0
    · have hc : (Expr.eval m s c).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true] at hb
        omega
      apply bind_ext
      simp only [hz,ite_true,Trace.bind,Trace.pay,← ic s t h hc]
    · have hc : (Expr.eval m s b).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      apply bind_ext
      simp only [hz,ite_false,Trace.bind,Trace.pay,← ib s t h hc]
  | save a b ia ib =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Expr.eval m (push s (Expr.eval m s a).out) b).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    rw [Expr.eval,Expr.eval,← ia s t h ha]
    apply bind_ext
    simp only [Trace.bind,Trace.pay,← ib _ _ (h.push _) hc]
  | fold a b c ia ib ic =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hd : (Expr.eval m s b).peak ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    have hl : (loop (fun i v => Expr.eval m (push (push s i) v) c)
          (Expr.eval m s b).out (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have he := loop_ext (fun i v hv => ic _ _ ((h.push i).push v) hv) _ hl
    rw [Expr.eval,Expr.eval,← ia s t h ha]
    apply bind_ext
    rw [← ib s t h hd]
    apply bind_ext
    exact he
  | seek a b ia ib =>
    intro s t h hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hl : (seek (fun i => Expr.eval m (push s i) b) 0 (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have he := seek_ext (fun i hi => ib _ _ (h.push i) hi) 0 _ hl
    rw [Expr.eval,Expr.eval,← ia s t h ha]
    apply bind_ext
    simpa only [Trace.bind,Trace.pay] using congrArg (fun v => (pay () 1 0).bind (fun _ => v)) he

end BSV2.RAM.FiniteWords
