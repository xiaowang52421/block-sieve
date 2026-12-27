import BSV2.LunaEdgesLowerExprCode
import BSV2.LunaSelectLowerLoop
import BSV2.LunaMovesStaticCmd

/-! Compilation of RAM commands with a fixed register prefix. -/
namespace BSV2.RAM.Lower

def cmdCode : Cmd → Mem → ℕ → Code
  | .skip, _, d => .lit d 0
  | .store a v, ρ, d => .seq (exprCode a ρ d)
      (.seq (exprCode v ρ (d+1)) (.store d (d+1)))
  | .seq a b, ρ, d => .seq (cmdCode a ρ d) (cmdCode b ρ d)
  | .branch a b c, ρ, d => .seq (exprCode a ρ d) (.branch d (cmdCode b ρ d) (cmdCode c ρ d))
  | .save a b, ρ, d => .seq (exprCode a ρ d) (cmdCode b (push ρ d) (d+1))
  | .repeatN a b, ρ, d => .seq (exprCode a ρ d) <| .seq (.lit (d+1) 0) <|
      .loop d (.seq (cmdCode b (push ρ (d+1)) (d+2)) (advanceCode d))

/-- The compiled command returns the source heap and preserves the fixed
register prefix. Scratch registers are unrestricted. -/
structure CmdSim (d : ℕ) (s : Cfg) (v : Trace Mem) (u : Trace Cfg) : Prop where
  mem : u.out.mem = v.out
  keep : ∀ i < d, u.out.regs i = s.regs i
  ticks : u.ticks ≤ 20*v.ticks
  peak : u.peak ≤ max 1 v.peak
  valid : u.valid = v.valid

def ExprRuns : Prop := ∀ (e : Expr) {ρ s : Mem} {c : Cfg} {d : ℕ},
  Agree e.regCount ρ s c → Below e.regCount ρ d →
    ∃ u, Exec (exprCode e ρ d) c u ∧ Sim d c (Expr.eval c.mem s e) u

def CmdSpec (a : Cmd) : Prop := ∀ {ρ s : Mem} {c : Cfg} {d : ℕ},
  Agree a.regCount ρ s c → Below a.regCount ρ d →
    ∃ u, Exec (cmdCode a ρ d) c u ∧ CmdSim d c (Cmd.eval c.mem s a) u

end BSV2.RAM.Lower

