import BSV2.LunaEdgesLowerSeekCode
import BSV2.LunaReachLowerFoldSpec

namespace BSV2.RAM.Lower

theorem seek_spec {a b : Expr} (ha : Spec a) (hb : Spec b) : Spec (.seek a b) := by
  intro ρ s c d hm hd
  have hca : a.regCount ≤ (Expr.seek a b).regCount := le_max_left ..
  have hcb : b.regCount-1 ≤ (Expr.seek a b).regCount := le_max_right ..
  have hmA := hm.mono hca
  have hdA := hd.mono hca
  have hmB := hm.mono hcb
  have hdB := hd.mono hcb
  change ∃ u, Exec (seekCode d (exprCode a ρ d)
      (exprCode b (BSV2.RAM.push ρ (d+1)) (d+2))) c u ∧
    Sim d c ((Expr.eval c.mem s a).bind fun k =>
      (Trace.pay () 1 0).bind fun _ =>
        Trace.seek (fun i => Expr.eval c.mem (BSV2.RAM.push s i) b) 0 k) u
  apply seekCode_ok
  · exact ha hmA hdA
  · intro i hi t ht
    have hm' := (hmB.keep hdB ht.keep).push ht.index
    have hd0 : Below (b.regCount-1) ρ (d+2) :=
      fun j hj => (hdB j hj).trans (by omega)
    have hd' := hd0.push (show d+1<d+2 by omega)
    have hlen : b.regCount ≤ b.regCount-1+1 := by omega
    obtain ⟨v,hv,hvs⟩ := hb (hm'.mono hlen) (hd'.mono hlen)
    rw [ht.mem] at hvs
    exact ⟨v,hv,hvs⟩
  · exact FiniteWords.expr_out_le a c.mem s
  · intro i
    exact FiniteWords.expr_out_le b c.mem (BSV2.RAM.push s i)

/-- Every expression is compiled into the primitive machine with at most
ten times the source cost and no increase in peak. -/
theorem exprCode_ok (e : Expr) : Spec e := by
  induction e with
  | lit x => exact lit_spec x
  | reg i => exact reg_spec i
  | load a ih => exact load_spec ih
  | op o a b ia ib => exact op_spec o ia ib
  | branch t y n it iy in' => exact branch_spec it iy in'
  | save a b ia ib => exact save_spec ia ib
  | fold a b c ia ib ic => exact fold_spec ia ib ic
  | seek a b ia ib => exact seek_spec ia ib

end BSV2.RAM.Lower
