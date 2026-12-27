import BSV2.LunaMovesStaticCmd

/-! Stack bounds count live pushes. Iteration reuses the same stack frame. -/
namespace BSV2.RAM

namespace Expr

def stackDepth : Expr → ℕ
  | .lit _ | .reg _ => 0
  | .load a => a.stackDepth
  | .op _ a b => max a.stackDepth b.stackDepth
  | .branch a b c => max a.stackDepth (max b.stackDepth c.stackDepth)
  | .save a b => max a.stackDepth (b.stackDepth+1)
  | .fold a b c => max a.stackDepth (max b.stackDepth (c.stackDepth+2))
  | .seek a b => max a.stackDepth (b.stackDepth+1)

/-- Every syntactic path fits the available number of pushes. -/
def stackSafe : Expr → ℕ → Prop
  | .lit _, _ | .reg _, _ => True
  | .load a, d => a.stackSafe d
  | .op _ a b, d => a.stackSafe d ∧ b.stackSafe d
  | .branch a b c, d => a.stackSafe d ∧ b.stackSafe d ∧ c.stackSafe d
  | .save a b, d => a.stackSafe d ∧ 1≤d ∧ b.stackSafe (d-1)
  | .fold a b c, d => a.stackSafe d ∧ b.stackSafe d ∧ 2≤d ∧ c.stackSafe (d-2)
  | .seek a b, d => a.stackSafe d ∧ 1≤d ∧ b.stackSafe (d-1)

theorem stackSafe_iff (e : Expr) (d : ℕ) : e.stackSafe d ↔ e.stackDepth ≤ d := by
  induction e generalizing d <;>
    simp_all only [stackSafe,stackDepth,max_le_iff, Nat.zero_le] <;> omega

theorem stackSafe_depth (e : Expr) : e.stackSafe e.stackDepth :=
  (e.stackSafe_iff _).mpr le_rfl

end Expr

namespace Cmd

def stackDepth : Cmd → ℕ
  | .skip => 0
  | .store a b => max a.stackDepth b.stackDepth
  | .seq a b => max a.stackDepth b.stackDepth
  | .branch a b c => max a.stackDepth (max b.stackDepth c.stackDepth)
  | .save a b => max a.stackDepth (b.stackDepth+1)
  | .repeatN a b => max a.stackDepth (b.stackDepth+1)

def stackSafe : Cmd → ℕ → Prop
  | .skip, _ => True
  | .store a b, d => a.stackSafe d ∧ b.stackSafe d
  | .seq a b, d => a.stackSafe d ∧ b.stackSafe d
  | .branch a b c, d => a.stackSafe d ∧ b.stackSafe d ∧ c.stackSafe d
  | .save a b, d => a.stackSafe d ∧ 1≤d ∧ b.stackSafe (d-1)
  | .repeatN a b, d => a.stackSafe d ∧ 1≤d ∧ b.stackSafe (d-1)

theorem stackSafe_iff (c : Cmd) (d : ℕ) : c.stackSafe d ↔ c.stackDepth ≤ d := by
  induction c generalizing d <;>
    simp_all only [stackSafe,stackDepth,Expr.stackSafe_iff,max_le_iff, Nat.zero_le] <;> omega

theorem stackSafe_depth (c : Cmd) : c.stackSafe c.stackDepth :=
  (c.stackSafe_iff _).mpr le_rfl

end Cmd
end BSV2.RAM



