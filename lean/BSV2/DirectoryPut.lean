import BSV2.DirectoryLift
import BSV2.LunaScaleDirectoryInsert

/-! Evaluate both source operands before appending the new write. -/
namespace BSV2.RAM.Directory
open Trace

def put (d : ℕ) (a b : Expr) : Cmd :=
  .save a (.save (raiseAt 0 b) (insert (d+2)))

theorem put_ok {B w t T P d n i j x y : ℕ} {m r : Mem} {a b : Expr}
    (R : Room B w t T P) (H : Header d w t r) (L : Layout B w t n m) (hn : n < T)
    (ha : Expr.Runs m r P i x a) (hb : Expr.Runs m r P j y b) (hx : x ≤ B) (hy : y ≤ B) :
    ∃ m', Cmd.Runs m r P (i+j+fee w) m' (put d a b) ∧ Appended w t n x y m m' := by
  obtain ⟨m',hu,he⟩ := insert_ok R ((H.push x).push y) L hn hx hy rfl rfl
  refine ⟨m',(Cmd.save_ok ha (Cmd.save_ok (raiseAt_ok hb x) hu)).mono ?_,he⟩
  have : 1 ≤ (w+1)^2 := Nat.pow_pos (by omega)
  unfold fee
  omega

end BSV2.RAM.Directory
