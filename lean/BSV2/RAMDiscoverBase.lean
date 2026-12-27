import BSV2.RAMScale

/-! Common input frame, smooth-prime threshold and bounds for capped search. -/
namespace BSV2.RAM
open Expr Cost Filter
variable {n B : ℕ}

def thresholdAt (i : ℕ) : Expr :=
  let e := op .mul (reg i) (reg i)
  op .add (op .mul e e) (lit 1)

theorem threshold_ok (m s : Mem) (i : ℕ) (hs : s i = n.sqrt) (hB : (n+2)^3 ≤ B) :
    Runs m s B 9 (threshold n) (thresholdAt i) := by
  obtain ⟨h₁,_,h₂⟩ := scale_small hB
  have hm := Nat.sqrt_le_self n
  have a := reg_ok m i (s:=s) (B:=B) (by omega)
  rw [hs] at a
  have hs2 := Nat.sqrt_le n
  have b := op_ok .mul a a (show n.sqrt*n.sqrt ≤ B by omega)
  have hs4 := Nat.mul_le_mul hs2 hs2
  have c := op_ok .mul b b (show n.sqrt*n.sqrt*(n.sqrt*n.sqrt) ≤ B by nlinarith)
  have d := op_ok .add c (lit_ok _ _ (show 1 ≤ B by omega))
    (show n.sqrt*n.sqrt*(n.sqrt*n.sqrt)+1 ≤ B by nlinarith)
  rw [threshold,show n.sqrt^4 = n.sqrt*n.sqrt*(n.sqrt*n.sqrt) by ring]
  exact d

theorem threshold_fits (h : ell n^3 < H n) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    threshold n * limit n ≤ B := by
  have hD : limit n ≤ n.sqrt :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show ell n^3 ≤ H n-1 by omega)).trans
      (sqrt_lower hn)
  have hT : threshold n ≤ (n+2)^2 := by
    have h2 := Nat.sqrt_le n
    rw [threshold,show n.sqrt^4 = n.sqrt*n.sqrt*(n.sqrt*n.sqrt) by ring]
    nlinarith [Nat.mul_le_mul h2 h2]
  have hm := Nat.sqrt_le_self n
  exact (Nat.mul_le_mul hT (show limit n ≤ n+2 by omega)).trans (by rwa [← pow_succ])

def discoveryFrame (s : Mem) (n : ℕ) :=
  push (push (push (push s n.sqrt) (H n)) (ell n)) (ell n^3)

end BSV2.RAM
