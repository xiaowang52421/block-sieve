import BSV2.LunaEdgesLowerExprCore
import BSV2.LunaReachLowerFoldCode

/-! The expression-level fold rule for the primitive compiler. -/
namespace BSV2.RAM.Lower

theorem fold_spec {a b e : Expr} (ha : Spec a) (hb : Spec b) (he : Spec e) :
    Spec (.fold a b e) := by
  intro ρ s c d hm hd
  have hca : a.regCount ≤ (Expr.fold a b e).regCount := by
    simp only [Expr.regCount]
    omega
  have hcb : b.regCount ≤ (Expr.fold a b e).regCount := by
    simp only [Expr.regCount]
    omega
  have hce : e.regCount-2 ≤ (Expr.fold a b e).regCount := by
    simp only [Expr.regCount]
    omega
  have hmA := hm.mono hca
  have hdA := hd.mono hca
  have hmB := hm.mono hcb
  have hdB := hd.mono hcb
  have hmE := hm.mono hce
  have hdE := hd.mono hce
  change ∃ u, Exec (foldCode d (exprCode a ρ d) (exprCode b ρ (d+1))
      (exprCode e (BSV2.RAM.push (BSV2.RAM.push ρ (d+2)) (d+1)) (d+3))) c u ∧
    Sim d c ((Expr.eval c.mem s a).bind fun k => (Expr.eval c.mem s b).bind fun z =>
      Trace.loop (fun i v => Expr.eval c.mem (BSV2.RAM.push (BSV2.RAM.push s i) v) e) z k) u
  apply foldCode_ok
  · exact ha hmA hdA
  · intro t hmem hkeep hcount
    have hm' := hmB.keep hdB hkeep
    have hd' : Below b.regCount ρ (d+1) :=
      fun i hi => (hdB i hi).trans (by omega)
    obtain ⟨v,hv,hvs⟩ := hb hm' hd'
    rw [hmem] at hvs
    exact ⟨v,hv,hvs⟩
  · intro i hi t ht
    have hm' := hmE.keep hdE ht.keep
    have hm'' := (hm'.push ht.index).push ht.accum
    have hd0 : Below (e.regCount-2) ρ (d+3) := fun j hj => (hdE j hj).trans (by omega)
    have hd'' := (hd0.push (show d+2<d+3 by omega)).push (show d+1<d+3 by omega)
    have hlen : e.regCount ≤ e.regCount-2+1+1 := by omega
    obtain ⟨u,hu,hus⟩ := he (hm''.mono hlen) (hd''.mono hlen)
    rw [ht.mem] at hus
    exact ⟨u,hu,hus⟩
  · exact FiniteWords.expr_out_le a c.mem s
  · exact FiniteWords.expr_out_le b c.mem s
  · intro i v
    exact FiniteWords.expr_out_le e c.mem (BSV2.RAM.push (BSV2.RAM.push s i) v)

end BSV2.RAM.Lower

