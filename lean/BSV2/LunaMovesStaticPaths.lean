import BSV2.LunaMovesStaticDepth

/-! Paths through evaluator calls, allowing every branch and loop body. -/
namespace BSV2.RAM
namespace Expr

inductive FramePath : Expr → ℕ → Prop where
  | here (e : Expr) : FramePath e 0
  | load {a d} : FramePath a d → FramePath (.load a) d
  | opLeft {o a b d} : FramePath a d → FramePath (.op o a b) d
  | opRight {o a b d} : FramePath b d → FramePath (.op o a b) d
  | test {a b c d} : FramePath a d → FramePath (.branch a b c) d
  | yes {a b c d} : FramePath b d → FramePath (.branch a b c) d
  | no {a b c d} : FramePath c d → FramePath (.branch a b c) d
  | saveValue {a b d} : FramePath a d → FramePath (.save a b) d
  | saveBody {a b d} : FramePath b d → FramePath (.save a b) (d+1)
  | foldCount {a b c d} : FramePath a d → FramePath (.fold a b c) d
  | foldInit {a b c d} : FramePath b d → FramePath (.fold a b c) d
  | foldStep {a b c d} : FramePath c d → FramePath (.fold a b c) (d+2)
  | seekBound {a b d} : FramePath a d → FramePath (.seek a b) d
  | seekTest {a b d} : FramePath b d → FramePath (.seek a b) (d+1)

theorem framePath_bound {e : Expr} {d : ℕ} (h : e.FramePath d) :
    d ≤ e.stackDepth := by
  induction h <;> (try simp only [stackDepth, le_max_iff] at *) <;> omega

end Expr
namespace Cmd

inductive FramePath : Cmd → ℕ → Prop where
  | here (c : Cmd) : FramePath c 0
  | storeAddress {a b d} : a.FramePath d → FramePath (.store a b) d
  | storeValue {a b d} : b.FramePath d → FramePath (.store a b) d
  | seqLeft {a b d} : FramePath a d → FramePath (.seq a b) d
  | seqRight {a b d} : FramePath b d → FramePath (.seq a b) d
  | test {a b c d} : a.FramePath d → FramePath (.branch a b c) d
  | yes {a b c d} : FramePath b d → FramePath (.branch a b c) d
  | no {a b c d} : FramePath c d → FramePath (.branch a b c) d
  | saveValue {a b d} : a.FramePath d → FramePath (.save a b) d
  | saveBody {a b d} : FramePath b d → FramePath (.save a b) (d+1)
  | repeatCount {a b d} : a.FramePath d → FramePath (.repeatN a b) d
  | repeatBody {a b d} : FramePath b d → FramePath (.repeatN a b) (d+1)

theorem framePath_bound {c : Cmd} {d : ℕ} (h : c.FramePath d) :
    d ≤ c.stackDepth := by
  induction h with
  | here c => exact Nat.zero_le _
  | storeAddress h | storeValue h | test h | saveValue h | repeatCount h =>
    have := Expr.framePath_bound h
    simp only [stackDepth]
    omega
  | seqLeft h ih | seqRight h ih | yes h ih | no h ih | saveBody h ih | repeatBody h ih =>
    simp only [stackDepth] at *
    omega

end Cmd
end BSV2.RAM


