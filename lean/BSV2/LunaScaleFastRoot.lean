import BSV2.LunaScaleFastRootMath

namespace BSV2.RAM
open Expr

def rootTrial : Expr :=
  op .add (reg 0) (op .shl (lit 1) (op .sub (op .sub (reg 2) (lit 1)) (reg 1)))

def rootBitStep : Expr :=
  save rootTrial (branch (op .lt (op .mul (reg 0) (reg 0)) (reg 4)) (reg 0) (reg 1))

def fastRoot : Expr :=
  save (op .add (reg 0) (lit 1))
    (save computeCeil (fold (reg 0) (lit 0) rootBitStep))

theorem rootTrial_word (n : ℕ) : (2*n)*(2*n) ≤ (n+2)^3 := by
  nlinarith [show 0 ≤ n^3 by positivity]

theorem rootBitStep_ok (m s : Mem) {n B k i r : ℕ}
    (hB : (n+2)^3 ≤ B) (hk : k ≤ B) (hi : i ≤ B)
    (hd : 2^(k-1-i) ≤ n) (hr : r*r ≤ n) :
    Runs m (push (push (push (push s (n+1)) k) i) r) B 20
      (if (r+2^(k-1-i))*(r+2^(k-1-i)) ≤ n then r+2^(k-1-i) else r)
      rootBitStep := by
  have hn : n+1 ≤ B := (scale_small hB).2.2.trans' (by omega)
  have hn' : n ≤ B := by omega
  have hr' : r ≤ n := (Nat.le_sqrt.mpr hr).trans (Nat.sqrt_le_self n)
  have hsum : r+2^(k-1-i) ≤ 2*n := by omega
  have hsq : (r+2^(k-1-i))*(r+2^(k-1-i)) ≤ B :=
    ((Nat.mul_le_mul hsum hsum).trans (rootTrial_word n)).trans hB
  have hval : r+2^(k-1-i) ≤ B :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (by simpa only [pow_two] using hsq)
  let v := push (push (push (push s (n+1)) k) i) r
  have a : Runs m v B 1 r (reg 0) := reg_ok _ _ (s:=v) (hr'.trans hn')
  have b : Runs m v B 1 i (reg 1) := reg_ok _ _ (s:=v) hi
  have c : Runs m v B 1 k (reg 2) := reg_ok _ _ (s:=v) hk
  have d := op_ok .sub (op_ok .sub c (lit_ok _ _ (show 1 ≤ B by omega))
    (show k-1 ≤ B by omega)) b (show k-1-i ≤ B by omega)
  have he : 1 <<< (k-1-i) ≤ B := by rw [Nat.one_shiftLeft]; omega
  have e := op_ok .shl (lit_ok _ _ (show 1 ≤ B by omega)) d he
  change Runs m v B 9 (1 <<< (k-1-i)) _ at e
  rw [Nat.one_shiftLeft] at e
  have f : Runs m v B 11 (r+2^(k-1-i)) rootTrial := op_ok .add a e hval
  let w := push v (r+2^(k-1-i))
  have g : Runs m w B 1 (r+2^(k-1-i)) (reg 0) := reg_ok _ _ (s:=w) hval
  have h : Runs m w B 1 r (reg 1) := reg_ok _ _ (s:=w) (hr'.trans hn')
  have h' : Runs m w B 1 (n+1) (reg 4) := reg_ok _ _ (s:=w) hn
  have tst := lt_ok (op_ok .mul g g hsq) h' (show 1 ≤ B by omega)
  change Runs m w B 5
    (if (r+2^(k-1-i))*(r+2^(k-1-i)) < n+1 then 1 else 0) _ at tst
  simp only [Nat.lt_succ_iff] at tst
  unfold rootBitStep
  by_cases ht : (r+2^(k-1-i))*(r+2^(k-1-i)) ≤ n
  · simp only [ht, ↓reduceIte] at tst ⊢
    exact (save_ok f (yes_ok tst (by decide) g (reg 1))).mono (by omega)
  · simp only [ht, ↓reduceIte] at tst ⊢
    exact (save_ok f (no_ok tst (reg 0) h)).mono (by omega)

end BSV2.RAM

