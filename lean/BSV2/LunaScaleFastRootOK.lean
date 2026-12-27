import BSV2.LunaScaleFastRoot

namespace BSV2.RAM
open Expr

theorem fastRoot_ok (m s : Mem) {n B : ℕ} (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s n) B (1000*(H n+1)^2) n.sqrt fastRoot := by
  obtain ⟨_, h₁, h₂⟩ := scale_small hB
  have hnB : n+1 ≤ B := by omega
  let k := Nat.clog 2 (n+1)
  have hkpos : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hk : k ≤ B := (clog_le (n+1)).trans hnB
  have hkH : k ≤ 2*H n := rootClog_bound n
  have hnk : n < 2^k := Nat.lt_of_lt_of_le (by omega : n < n+1)
    (Nat.le_pow_clog (by decide : 1 < 2) (n+1))
  have hp : 2^(k-1) ≤ n := Nat.le_of_lt_succ
    (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n+1))
  let u := push s n
  let v := push u (n+1)
  let w := push v k
  have a : Runs m u B 3 (n+1) (op .add (reg 0) (lit 1)) :=
    op_ok .add (reg_ok _ _ (s:=u) (show n ≤ B by omega))
      (lit_ok _ _ (show 1 ≤ B by omega)) hnB
  have b : Runs m v B (8*k+9) k computeCeil :=
    ceil_ok m u (n:=n+1) (by omega)
  have c : Runs m w B 1 k (reg 0) := reg_ok _ _ (s:=w) hk
  have d : Runs m w B 1 0 (lit 0) := lit_ok _ _ (Nat.zero_le _)
  have st (i : ℕ) (hi : i < k) :
      Runs m (push (push w i) (rootPrefix n k i)) B 20
        (rootPrefix n k (i+1)) rootBitStep := by
    have hd : 2^(k-1-i) ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k-1-i ≤ k-1)).trans hp
    exact rootBitStep_ok m u hB hk (by omega) hd (rootPrefix_bounds n k hnk i (by omega)).1
  have e := fold_ok c d hk (rootPrefix n k) rfl st
  rw [rootPrefix_final n k hnk] at e
  have f := save_ok a (save_ok b e)
  change Runs m u B _ _ fastRoot at f
  exact f.mono (by nlinarith)

end BSV2.RAM
