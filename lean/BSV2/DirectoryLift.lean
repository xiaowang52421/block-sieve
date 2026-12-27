import BSV2.DirectoryBasic

/-! Save one argument while evaluating another in the same initial environment. Raising de Bruijn indices does not change any component of the trace. -/
namespace BSV2.RAM.Directory
open Trace

def raiseAt (d : ℕ) : Expr → Expr
  | .lit x => .lit x
  | .reg i => .reg (if i < d then i else i+1)
  | .load a => .load (raiseAt d a)
  | .op o a b => .op o (raiseAt d a) (raiseAt d b)
  | .branch a b c => .branch (raiseAt d a) (raiseAt d b) (raiseAt d c)
  | .save a b => .save (raiseAt d a) (raiseAt (d+1) b)
  | .fold a b c => .fold (raiseAt d a) (raiseAt d b) (raiseAt (d+2) c)
  | .seek a b => .seek (raiseAt d a) (raiseAt (d+1) b)

def Inserted (d : ℕ) (s r : Mem) := ∀ i, r (if i < d then i else i+1) = s i

variable {s r m : Mem} {d : ℕ}

theorem Inserted.push (h : Inserted d s r) (x : ℕ) :
    Inserted (d+1) (RAM.push s x) (RAM.push r x) := by
  rintro (_|i)
  · simp [RAM.push]
  · by_cases hi : i < d
    · simpa [RAM.push,hi] using h i
    · simpa [RAM.push,hi] using h i

theorem raiseAt_eval (a : Expr) (h : Inserted d s r) :
    Expr.eval m r (raiseAt d a) = Expr.eval m s a := by
  induction a generalizing d s r with
  | lit => rfl
  | reg i => simp only [raiseAt,Expr.eval,h i]
  | load a ih => simp only [raiseAt,Expr.eval,ih h]
  | op _ _ _ ia ib => simp only [raiseAt,Expr.eval,ia h,ib h]
  | branch _ _ _ ia ib ic => simp only [raiseAt,Expr.eval,ia h,ib h,ic h]
  | save _ _ ia ib => simp only [raiseAt,Expr.eval,ia h,ib (h.push _)]
  | fold _ _ _ ia ib ic => simp only [raiseAt,Expr.eval,ia h,ib h,ic ((h.push _).push _)]
  | seek _ _ ia ib => simp only [raiseAt,Expr.eval,ia h,ib (h.push _)]

theorem raiseAt_ok {a : Expr} {B k y : ℕ} (h : Expr.Runs m s B k y a) (x : ℕ) :
    Expr.Runs m (push s x) B k y (raiseAt 0 a) := by
  have hc : Inserted 0 s (push s x) := fun i => by simp [push]
  unfold Expr.Runs
  rw [raiseAt_eval a hc]
  exact h

end BSV2.RAM.Directory
