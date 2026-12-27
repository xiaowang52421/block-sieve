import BSV2.FlatBasic
import BSV2.LunaMovesDirectorySeek

/-! The direct-address translation charges for every executed instruction. -/
namespace BSV2.RAM.Flat
open Trace BSV2.RAM.Directory
variable {B P t : ℕ} {m : Mem}

private theorem translate_eval (hB : t+B ≤ P) (a : Expr) :
    ∀ {d s r}, Env d t s r → (Expr.eval (atBase t m) s a).peak ≤ B →
      (Expr.eval (atBase t m) s a).valid = true →
      Expr.Runs m r P ((Expr.eval (atBase t m) s a).ticks * 3)
        (Expr.eval (atBase t m) s a).out (translate d a) := by
  have hBP : B ≤ P := by omega
  induction a with
  | lit x =>
    intro d s r h hp hv
    exact scaled_pay x 1 x (hp.trans hBP) (by decide)
  | reg i =>
    intro d s r h hp hv
    by_cases hi : i < d
    · simp only [translate,hi,ite_true,Expr.Runs,Expr.eval,h.low i hi]
      exact scaled_pay (s i) 1 (s i) ((show s i ≤ B from hp).trans hBP) (by decide)
    · simp only [translate,hi,ite_false,Expr.Runs,Expr.eval,h.high i (by omega)]
      exact scaled_pay 0 1 0 (Nat.zero_le _) (by decide)
  | load a ih =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hva : (Expr.eval (atBase t m) s a).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.and_true] using hv
    have hx : (Expr.eval (atBase t m) s a).out ≤ B :=
      Expr.result_le (show Expr.Runs (atBase t m) s B _ _ a from ⟨rfl,le_rfl,ha,hva⟩)
    have hy : m (t+(Expr.eval (atBase t m) s a).out) ≤ B :=
      (le_max_right _ _).trans hp
    have ht : t ≤ P := by omega
    have hr := Expr.reg_ok m d (show r d ≤ P by rw [h.base]; exact ht)
    have hs := ih h ha hva
    have hadd := Expr.op_ok .add hr hs (show Op.run .add (r d)
      (Expr.eval (atBase t m) s a).out ≤ P by
        simp only [Op.run,h.base]; omega)
    have hload := Expr.load_ok hadd (show m (Op.run .add (r d)
      (Expr.eval (atBase t m) s a).out) ≤ P by
        simpa only [Op.run,h.base] using hy.trans hBP)
    simpa only [translate,Expr.Runs,Expr.eval,Trace.bind,Trace.pay,atBase,Op.run,
      Op.time,Op.legal,h.base] using
      hload.mono (show 1+(((Expr.eval (atBase t m) s a).ticks*3)+1)+1 ≤
        ((Expr.eval (atBase t m) s a).ticks+1)*3 by omega)
  | op o a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval (atBase t m) s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval (atBase t m) s a).valid = true ∧
        (Expr.eval (atBase t m) s b).valid = true ∧
        o.legal (Expr.eval (atBase t m) s b).out = true := by
      simpa only [Expr.eval,Trace.bind,Bool.and_eq_true] using hv
    have ho : o.run (Expr.eval (atBase t m) s a).out
        (Expr.eval (atBase t m) s b).out ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (ib h hb hv'.2.1) ?_
    exact ⟨rfl,Nat.le_mul_of_pos_right _ (by decide),ho.trans hBP,hv'.2.2⟩
  | branch a b c ia ib ic =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hva : (Expr.eval (atBase t m) s a).valid = true := by
      have hv' := hv
      simp only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] at hv'
      exact hv'.1
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hva) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) (by decide : 0 < 3)) ?_
    by_cases hz : (Expr.eval (atBase t m) s a).out = 0
    · have hc : (Expr.eval (atBase t m) s c).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true] at hp
        omega
      have hvc : (Expr.eval (atBase t m) s c).valid = true := by
        have hv' := hv
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true,Bool.true_and,
          Bool.and_eq_true] at hv'
        exact hv'.2
      simp only [hz,ite_true]
      exact ic h hc hvc
    · have hb : (Expr.eval (atBase t m) s b).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false] at hp
        omega
      have hvb : (Expr.eval (atBase t m) s b).valid = true := by
        have hv' := hv
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false,Bool.true_and,
          Bool.and_eq_true] at hv'
        exact hv'.2
      simp only [hz,ite_false]
      exact ib h hb hvb
  | save a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval (atBase t m) (push s (Expr.eval (atBase t m) s a).out) b).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval (atBase t m) s a).valid = true ∧
        (Expr.eval (atBase t m) (push s (Expr.eval (atBase t m) s a).out) b).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) (by decide : 0 < 3)) ?_
    exact ib (h.push _) hb hv'.2
  | fold a b c ia ib ic =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hb : (Expr.eval (atBase t m) s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hl : (loop (fun i u => Expr.eval (atBase t m) (push (push s i) u) c)
        (Expr.eval (atBase t m) s b).out (Expr.eval (atBase t m) s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval (atBase t m) s a).valid = true ∧
        (Expr.eval (atBase t m) s b).valid = true ∧
        (loop (fun i u => Expr.eval (atBase t m) (push (push s i) u) c)
          (Expr.eval (atBase t m) s b).out (Expr.eval (atBase t m) s a).out).valid = true := by
      simpa only [Expr.eval,Trace.bind,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (ib h hb hv'.2.1) ?_
    exact scaled_loop (fun i u hi hu => ic ((h.push i).push u) hi hu)
      hBP (by decide) _ hl hv'.2.2
  | seek a b ia ib =>
    intro d s r h hp hv
    have ha : (Expr.eval (atBase t m) s a).peak ≤ B := (le_max_left _ _).trans hp
    have hl : (seek (fun i => Expr.eval (atBase t m) (push s i) b) 0
        (Expr.eval (atBase t m) s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hv' : (Expr.eval (atBase t m) s a).valid = true ∧
        (seek (fun i => Expr.eval (atBase t m) (push s i) b) 0
          (Expr.eval (atBase t m) s a).out).valid = true := by
      simpa only [Expr.eval,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] using hv
    simp only [translate,Expr.eval]
    refine scaled_bind (ia h ha hv'.1) ?_
    refine scaled_bind (scaled_pay () 1 0 (Nat.zero_le _) (by decide : 0 < 3)) ?_
    exact scaled_seek (fun i hi hu => ib (h.push i) hi hu) hBP (by decide) 0 _ hl hv'.2

/-- Translation preserves the result and uses at most three instructions per
    instruction of the original execution. -/
theorem translate_ok {d t B P k x : ℕ} {m s r : Mem} {a : Expr}
    (hB : t+B ≤ P) (h : Env d t s r) (ha : Expr.Runs (atBase t m) s B k x a) :
    Expr.Runs m r P (k*3) x (translate d a) := by
  have hg := translate_eval hB a h ha.2.2.1 ha.2.2.2
  rw [ha.1] at hg
  exact hg.mono (Nat.mul_le_mul_right _ ha.2.1)

end BSV2.RAM.Flat
