import BSV2.LunaReachDirectoryFetch

/-! Translate virtual registers and loads to the compact directory. -/
namespace BSV2.RAM.Directory

def translate (d : ℕ) : Expr → Expr
  | .lit x => .lit x
  | .reg i => if i < d then .reg i else .lit 0
  | .load a => fetch d (translate d a)
  | .op o a b => .op o (translate d a) (translate d b)
  | .branch a b c => .branch (translate d a) (translate d b) (translate d c)
  | .save a b => .save (translate d a) (translate (d+1) b)
  | .fold a b c => .fold (translate d a) (translate d b) (translate (d+2) c)
  | .seek a b => .seek (translate d a) (translate (d+1) b)

end BSV2.RAM.Directory
