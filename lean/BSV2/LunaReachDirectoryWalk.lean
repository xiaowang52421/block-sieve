import BSV2.LunaReachDirectoryCode

/-! Walk a prefix of a directory path. The key remains in its original
register while the fold carries the current record number. -/
namespace BSV2.RAM.Directory
open Expr
noncomputable section
variable {d key w t T B P n k q x : ℕ} {m s : Mem} {depth : Expr}

def walkE (d key : ℕ) (depth : Expr) : Expr :=
  fold depth (load (reg (d+1)))
    (childE (d+2) (reg 0) (reg 1) (bitE (reg (key+2)) (reg 1)))

theorem walk_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n ≤ T) (hx : x ≤ B) (ex : s key = x)
    (ha : Runs m s P k q depth) (hq : q ≤ w) :
    Runs m s P (k+100*(q+1)) (walk w t m x q) (walkE d key depth) := by
  have hw : w ≤ P := by have := R.width; omega
  have ht : t ≤ P := (Nat.le_of_lt (base_lt_block w t 0)).trans
    ((block_mono w t (Nat.zero_le (T+1))).trans R.space)
  have hbase : Runs m s P 2 n (load (reg (d+1))) := by
    have h := read_ok (slot_ok m (d+1) H.base ht) L.head (hn.trans (R.count))
    exact h
  have hs (i : ℕ) (hi : i < q) :
      Runs m (push (push s i) (walk w t m x i)) P 50 (walk w t m x (i+1))
        (childE (d+2) (reg 0) (reg 1) (bitE (reg (key+2)) (reg 1))) := by
    let v := push (push s i) (walk w t m x i)
    have hH : Header (d+2) w t v := (H.push i).push _
    have hiw : i < w := hi.trans_le hq
    have hiP : i ≤ P := hiw.le.trans hw
    have hjP : walk w t m x i ≤ P := (L.walk_le x hiw.le).trans (hn.trans R.count)
    have hj : Runs m v P 1 (walk w t m x i) (reg 0) :=
      slot_ok m 0 rfl hjP
    have hi' : Runs m v P 1 i (reg 1) := slot_ok m 1 rfl hiP
    have hx' : Runs m v P 1 x (reg (key+2)) := slot_ok m (key+2) ex (hx.trans R.word)
    have hb := bitE_ok R hx' hi'
    have hc := childE_ok R hH L hn hj hi' hb
      (L.walk_le x hiw.le) hiw
    exact hc.mono (by decide)
  have h := fold_ok ha hbase (Expr.result_le ha) (walk w t m x) L.head hs
  exact h.mono (by omega)

end
end BSV2.RAM.Directory
