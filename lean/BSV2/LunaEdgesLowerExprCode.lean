import BSV2.LunaEdgesLowerSim

namespace BSV2.RAM.Lower

/-- Compile with result in register d. Registers below d are preserved. The
renaming ρ is known when the finite syntax is compiled. -/
def exprCode : Expr → Mem → ℕ → Code
  | .lit x, _, d => .lit d x
  | .reg i, ρ, d => .mov d (ρ i)
  | .load a, ρ, d => .seq (exprCode a ρ d) (.load d d)
  | .op o a b, ρ, d => .seq (exprCode a ρ d)
      (.seq (exprCode b ρ (d+1)) (.op d o d (d+1)))
  | .branch t y n, ρ, d => .seq (exprCode t ρ d)
      (.branch d (exprCode y ρ d) (exprCode n ρ d))
  | .save a b, ρ, d => .seq (exprCode a ρ d)
      (.seq (exprCode b (BSV2.RAM.push ρ d) (d+1)) (.mov d (d+1)))
  | .fold a b e, ρ, d => foldCode d (exprCode a ρ d) (exprCode b ρ (d+1))
      (exprCode e (BSV2.RAM.push (BSV2.RAM.push ρ (d+2)) (d+1)) (d+3))
  | .seek a e, ρ, d => seekCode d (exprCode a ρ d)
      (exprCode e (BSV2.RAM.push ρ (d+1)) (d+2))

end BSV2.RAM.Lower

