import BSV2.LunaMovesDirectorySyntax
import BSV2.LunaMovesDirectorySeek

/-! The translation preserves values, validity and the scaled actual trace cost. -/
namespace BSV2.RAM.Directory
open Trace
noncomputable section
variable {B w t T P n : ℕ} {z v m : Mem}

theorem translate_eval (R : Room B w t T P) (S : State B w t n z v m) (hn : n ≤ T)
    (a : Expr) :
    ∀ {d s r}, Env d w t s r → (Expr.eval v s a).peak ≤ B →
      (Expr.eval v s a).valid = true →
      Expr.Runs m r P ((Expr.eval v s a).ticks * fee w) (Expr.eval v s a).out (translate d a) := by
  have hf : 0 < fee w := by unfold fee; positivity
  induction a with
  | lit x =>
    intro d s r h hp hv
    exact scaled_pay x 1 x (hp.trans R.word) hf
  | reg i =>
    intro d s r h hp hv
    by_cases hi : i < d
    · simp only [translate,hi,ite_true,Expr.Runs,Expr.eval,h.low i hi]
      exact scaled_pay (s i) 1 (s i) ((show s i ≤ B from hp).trans R.word) hf
    · simp only [translate,hi,ite_false,Expr.Runs,Expr.eval,h.high i (by omega)]
      exact scaled_pay 0 1 0 (Nat.zero_le _) hf
  | load a ih =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hva : (Expr.eval v s a).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.and_true] using hv
    have ha' := ih h ha hva
    have hx : (Expr.eval v s a).out ≤ B :=
      Expr.result_le (show Expr.Runs v s B _ _ a from ⟨rfl,le_rfl,ha,hva⟩)
    have hg := fetch_ok R h.toHeader S.toLayout hn ha' hx
    simpa only [translate,Expr.eval,Trace.bind,Trace.pay,S.reads _ hx, Nat.add_mul,one_mul] using hg
  | op o a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval v s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval v s a).valid = true ∧ (Expr.eval v s b).valid = true ∧
        o.legal (Expr.eval v s b).out = true := by
      simpa only [Expr.eval,Trace.bind,Bool.and_eq_true] using hv
    have ho : o.run (Expr.eval v s a).out (Expr.eval v s b).out ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (ib h hb hv'.2.1) ?_
    exact ⟨rfl,Nat.le_mul_of_pos_right _ hf,ho.trans R.word,hv'.2.2⟩
  | branch a b c ia ib ic =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hva : (Expr.eval v s a).valid = true := by
      have hv' := hv
      simp only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] at hv'
      exact hv'.1
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hva) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) hf) ?_
    by_cases hz : (Expr.eval v s a).out = 0
    · have hc : (Expr.eval v s c).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true] at hp
        omega
      have hvc : (Expr.eval v s c).valid = true := by
        have hv' := hv
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true,Bool.true_and,
          Bool.and_eq_true] at hv'
        exact hv'.2
      simp only [hz,ite_true]
      exact ic h hc hvc
    · have hb : (Expr.eval v s b).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false] at hp
        omega
      have hvb : (Expr.eval v s b).valid = true := by
        have hv' := hv
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false,Bool.true_and,
          Bool.and_eq_true] at hv'
        exact hv'.2
      simp only [hz,ite_false]
      exact ib h hb hvb
  | save a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval v (push s (Expr.eval v s a).out) b).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval v s a).valid = true ∧
        (Expr.eval v (push s (Expr.eval v s a).out) b).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) hf) ?_
    exact ib (h.push _) hb hv'.2
  | fold a b c ia ib ic =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval v s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hl : (loop (fun i u => Expr.eval v (push (push s i) u) c)
        (Expr.eval v s b).out (Expr.eval v s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval v s a).valid = true ∧ (Expr.eval v s b).valid = true ∧
        (loop (fun i u => Expr.eval v (push (push s i) u) c)
          (Expr.eval v s b).out (Expr.eval v s a).out).valid = true := by
      simpa only [Expr.eval,Trace.bind,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (ib h hb hv'.2.1) ?_
    exact scaled_loop (fun i u hi hu => ic ((h.push i).push u) hi hu)
      R.word hf _ hl hv'.2.2
  | seek a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval v s a).peak ≤ B := (le_max_left _ _).trans hp
    have hl : (seek (fun i => Expr.eval v (push s i) b) 0 (Expr.eval v s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval v s a).valid = true ∧
        (seek (fun i => Expr.eval v (push s i) b) 0 (Expr.eval v s a).out).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) hf) ?_
    exact scaled_seek (fun i hi hu => ib (h.push i) hi hu) R.word hf 0 _ hl hv'.2

theorem translate_ok (R : Room B w t T P) (H : Env d w t s r)
    (S : State B w t n z v m) (hn : n ≤ T) (ha : Expr.Runs v s B k x a) :
    Expr.Runs m r P (k * fee w) x (translate d a) := by
  have h := translate_eval R S hn a H ha.2.2.1 ha.2.2.2
  rw [ha.1] at h
  exact h.mono (Nat.mul_le_mul_right _ ha.2.1)

end
end BSV2.RAM.Directory


