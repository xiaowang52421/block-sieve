import BSV2.MachineCompile
import BSV2.LunaEdgesLowerExpr

/-! A total compilation theorem for every finite source command. All premises concern only that particular run and the sizes of its finite input and register file. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

theorem compile_ok (q : Cmd) : Compiles q (compile q) :=
  compile_of_expressions (fun e => exprCode_ok e) q

theorem executes (q : Cmd) {R : ℕ} {m r out : Mem} {w : Data M R}
    (hM : 1<M) (hr : slots (compile q) ≤ R) (hw : Models ⟨m,r⟩ w)
    (h : Cmd.Runs m r (M-1) t out q) :
    ∃ d ≤ 40*t, ∃ v,
      run (compile q) d (start (compile q) w) = some (stop (compile q) v) ∧
      ∀ a : Fin M, out a.val = (v.mem a).val := by
  obtain ⟨v,⟨d,hd,hv⟩,he⟩ := compile_ok q hM hr hw h
  exact ⟨d,hd,v,hv,he⟩

end BSV2.RAM.Machine
