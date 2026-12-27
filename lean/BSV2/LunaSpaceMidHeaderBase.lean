import BSV2.LunaRateMidSum
import BSV2.LunaSpaceMidTables
import BSV2.RAMLog

namespace BSV2.Grid

theorem height_log (n : ℕ) (hn : 0 < n) : H n = Nat.log 2 n / 2 + 1 := by
  let L := Nat.log 2 n
  have hlo : 2^(L/2) ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : L/2+L/2 ≤ L)).trans
      (Nat.pow_log_le_self 2 hn.ne'))
  have hhi : n.sqrt < 2^(L/2+1) := Nat.sqrt_lt.mpr (by
    have h : n < 2^(2*(L/2+1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega))
    rw [show 2*(L/2+1) = (L/2+1)+(L/2+1) by omega,pow_add] at h
    exact h)
  have h1 := Nat.le_log_of_pow_le (by decide : 1<2) hlo
  have h2 := Nat.log_lt_of_lt_pow (Nat.sqrt_pos.mpr hn).ne' hhi
  unfold H
  change Nat.log 2 n.sqrt + 1 = L/2+1
  omega

end BSV2.Grid

namespace BSV2.RAM.Lookup
open Grid
open BSV2.RAM

structure MidReady (w : Mem) (d n : ℕ) : Prop where
  height : w d = H n
  bits : w (d+1) = midBits n
  size : w (d+2) = midSize n
  logs : ArrayAt w (d+3) (midSize n+1) (Nat.log 2)
  mids : ArrayAt w (d+3+(midSize n+1)) (midSize n+1)
    (fun r => midpointSum (midSize n) (midSize n+r))

end BSV2.RAM.Lookup
