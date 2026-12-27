import BSV2.LunaReachDirectoryWalk

/-! Read an arbitrary computed address from the sparse directory. -/
namespace BSV2.RAM.Directory
open Expr
noncomputable section
variable {d w t T B P n k x : ℕ} {m s : Mem}

def fetch (d : ℕ) (a : Expr) : Expr :=
  save a (load (op .add (blockE (d+1) (walkE (d+1) 0 (reg (d+1)))) (lit 1)))

theorem fetch_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n ≤ T)
    (ha : Runs m s P k x a) (hx : x ≤ B) :
    Runs m s P (k+fee w) (readAt w t m x) (fetch d a) := by
  let v := push s x
  have hH : Header (d+1) w t v := H.push x
  have hw : w ≤ P := by have := R.width; omega
  have hd : Runs m v P 1 w (reg (d+1)) := slot_ok m _ hH.width hw
  have ht := walk_ok R hH L hn hx (show v 0 = x from rfl) hd le_rfl
  have hj : walk w t m x w ≤ T+1 := (L.walk_le x le_rfl).trans (hn.trans (Nat.le_succ _))
  have hb := blockE_ok R hH ht hj
  have haddr : block w t (walk w t m x w)+1 ≤ P := by
    have h := (block_mono w t (show walk w t m x w+1 ≤ T+1 by
      have := L.walk_le x le_rfl
      omega)).trans R.space
    rw [block_succ] at h
    omega
  have he := add_ok hb (lit_ok m v (show 1 ≤ P by have := R.four; omega)) haddr
  have ho := read_ok he rfl ((L.value _ (L.walk_le x le_rfl)).trans R.word)
  have h := save_ok ha ho
  change Runs m s P _ (readAt w t m x) (fetch d a) at h
  exact h.mono (by unfold fee; nlinarith [Nat.zero_le (w^2)])

end
end BSV2.RAM.Directory
