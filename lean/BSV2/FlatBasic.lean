import BSV2.RAMArrays
import BSV2.RAMRules
import BSV2.LunaMovesDirectorySeek

/-! Relocate a bounded direct-address calculation to a contiguous interval. The original memory may have arbitrary contents, including inputs. -/
namespace BSV2.RAM.Flat
open Trace
variable {d t B P k : ℕ} {m v s r : Mem}

def atBase (t : ℕ) (m : Mem) : Mem := fun i => m (t+i)

structure Env (d t : ℕ) (s r : Mem) : Prop where
  base : r d = t
  low : ∀ i < d, r i = s i
  high : ∀ i, d ≤ i → s i = 0

theorem Env.push (h : Env d t s r) (x : ℕ) :
    Env (d+1) t (RAM.push s x) (RAM.push r x) := by
  refine ⟨h.base,?_,?_⟩
  · rintro (_|i) hi
    · rfl
    · exact h.low i (Nat.lt_of_succ_lt_succ hi)
  · rintro (_|i) hi
    · omega
    · exact h.high i (Nat.le_of_succ_le_succ hi)

def translate (d : ℕ) : Expr → Expr
  | .lit x => .lit x
  | .reg i => if i < d then .reg i else .lit 0
  | .load a => .load (.op .add (.reg d) (translate d a))
  | .op op a b => .op op (translate d a) (translate d b)
  | .branch a b c => .branch (translate d a) (translate d b) (translate d c)
  | .save a b => .save (translate d a) (translate (d+1) b)
  | .fold a b c => .fold (translate d a) (translate d b) (translate (d+2) c)
  | .seek a b => .seek (translate d a) (translate (d+1) b)

def relocate (d : ℕ) : Cmd → Cmd
  | .skip => .skip
  | .store a b => .store (.op .add (.reg d) (translate d a)) (translate d b)
  | .seq a b => .seq (relocate d a) (relocate d b)
  | .branch a b c => .branch (translate d a) (relocate d b) (relocate d c)
  | .save a b => .save (translate d a) (relocate (d+1) b)
  | .repeatN a b => .repeatN (translate d a) (relocate (d+1) b)

def Sim (B t P : ℕ) (m : Mem) (source target : Trace Mem) : Prop :=
  ∃ w, Good P (source.ticks * 3) w target ∧ atBase t w = source.out ∧ Keeps t (B+1) m w

end BSV2.RAM.Flat
