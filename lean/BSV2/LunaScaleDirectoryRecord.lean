import BSV2.LunaScaleDirectoryData
import BSV2.LunaReachDirectoryCode

/-! Expressions that address the next record while the head is unchanged. -/
namespace BSV2.RAM.Directory
open Trace Expr
noncomputable section
variable {B w t T P d n : ℕ} {m s : Mem}

def freshE (d : ℕ) : Expr :=
  blockE d (op .add (load (reg (d+1))) (lit 1))

theorem freshE_ok (R : Room B w t T P) (H : Header d w t s)
    (hm : m t = n) (hn : n < T) :
    Runs m s P 12 (block w t (n+1)) (freshE d) := by
  have ht : t ≤ P := (base_lt_block w t 0).le.trans
    ((block_mono w t (show 0 ≤ T+1 by omega)).trans R.space)
  have h0 := read_ok (slot_ok m (d+1) H.base ht) hm
    (show n ≤ P by have := R.count; omega)
  have h1 := add_ok h0 (lit_ok m s (show 1 ≤ P by have := R.four; omega))
    (show n+1 ≤ P by have := R.count; omega)
  exact (blockE_ok R H h1 (show n+1 ≤ T+1 by omega)).mono (by omega)

theorem fresh_end_le (R : Room B w t T P) (hn : n < T) :
    block w t (n+1)+2+w ≤ P := by
  rw [← block_succ]
  exact (block_mono w t (show n+1+1 ≤ T+1 by omega)).trans R.space

end
end BSV2.RAM.Directory
