import BSV2.DirectTime
import BSV2.RecoverTables

/-! The ordinary packet traversal, the two table builds, initialization,
reverse traversal and shared reducer are charged together. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle
open BSV2.RAM
variable {n b W : ℕ}

def splitAuxTime (n : ℕ) :=
  2*(82+Prefix.scanTime 125 n) + Prefix.scanTime 11 n + Prefix.scanTime 157 n + (43+23*n.sqrt)

def splitCharge (n W : ℕ) :=
  (∑ v ∈ Boundary.regular n n.sqrt W (H n) (ell n), (loadTime n v + batchTime n v)) +
    splitAuxTime n

theorem split_aux_le (l : Large n b) (hw : n.sqrt ≤ W) :
    splitAuxTime n ≤ 30000*W*ell n^9 := by
  have hm := l.sqrt_pos
  have hW := hm.trans_le hw
  have he : 1 ≤ ell n := Nat.succ_pos _
  have he' : ell n ≤ ell n^9 := Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ W*ell n^9 := Nat.mul_pos hW (pow_pos (by omega) _)
  have h2 : n.sqrt ≤ W*ell n^9 := hw.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have h3 : n.sqrt*ell n ≤ W*ell n^9 := Nat.mul_le_mul hw he'
  unfold splitAuxTime Prefix.scanTime
  nlinarith only [h1,h2,h3]

theorem split_charge_le (l : Large n b) (hw : n.sqrt ≤ W) :
    splitCharge n W ≤ (ordinaryFactor*402703310+30000)*W*ell n^9 := by
  have h₁ : (∑ v ∈ Boundary.regular n n.sqrt W (H n) (ell n),
      (loadTime n v + batchTime n v)) ≤ ordinaryFactor*402703310*W*ell n^9 := by
    refine (sum_le_sum (g:=fun v => ordinaryTime n v) ?_).trans (ordinary_sum l hw)
    intro v hv
    unfold ordinaryTime coreTime
    omega
  calc
    _ ≤ ordinaryFactor*402703310*W*ell n^9 + 30000*W*ell n^9 :=
      Nat.add_le_add h₁ (split_aux_le l hw)
    _ = _ := by ring

end BSV2.RAM.Packets
