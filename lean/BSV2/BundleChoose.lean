import BSV2.BundlePivot

/-! Scan the divisor count field of each occupied row and keep the
last eligible rank. No precomputed pivot is passed to this query. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle Prefix
variable {n b v D B i k t r : ℕ} {m s : Mem} {e g : Expr}

def chooseStep := branch (op .lt (fieldE 1 next) (op .add (reg 2) (lit 1))) next (reg 0)
def choose := fold (load (reg 1)) (lit 0) chooseStep
def chooseTime (n : ℕ) := 5+30*ell n*23

theorem choose_ok (l : Large n b) (h : Page n v D B m) (hr : Regular n v)
    (hk : s 0=BSV2.Bundle.cap n) (hd : s 1=D) :
    Runs m s B (chooseTime n) (cutRank n v) choose := by
  let R (i : ℕ) := min i (cutRank n v)
  have hb := h.small
  have hi := h.depth
  have he := cutRank_le n v
  have hc : BSV2.Bundle.cap n ≤ n :=
    (Nat.div_le_self ..).trans ((height_le (Nat.sqrt_pos.mp l.sqrt_pos)).trans (Nat.sqrt_le_self n))
  have step (i : ℕ) (hj : i < degree v) :
      Runs m (push (push s i) (R i)) B 20 (R (i+1)) chooseStep := by
    let z := push (push s i) (R i)
    have I := slot_ok m 1 (s:=z) (x:=i) rfl (by omega : i≤B)
    have O := lit_ok m z (by omega : 1≤B)
    have K := slot_ok m 2 (s:=z) hk (by omega : BSV2.Bundle.cap n ≤ B)
    have N := add_ok I O (by omega)
    have H := lt_ok (h.count (s:=z) hd N hj) (add_ok K O (by omega)) (by omega)
    simp only [Nat.lt_succ_iff,fits_iff l hj] at H
    unfold chooseStep
    by_cases ht : i<cutRank n v
    · rw [ite_eq_left ht] at H
      rw [show R (i+1) = i+1 from min_eq_left ht]
      exact yes_ok H one_ne_zero N _
    · rw [ite_eq_right ht] at H
      rw [show R (i+1)=R i by unfold R; omega]
      have A := slot_ok m 0 (s:=z) (x:=R i) rfl (by unfold R; omega : R i ≤ B)
      exact (no_ok H _ A).mono (by omega)
  have L := h.length hd
  have X := fold_ok L (lit_ok _ _ (Nat.zero_le _)) (result_le L) R (by simp [R]) step
  rw [show R (degree v) = cutRank n v from min_eq_right he] at X
  exact X.mono (by unfold chooseTime; have := hr.budget.axes; omega)

def pivotE (k d : Expr) := Expr.call [k,d] choose
theorem pivot_ok (l : Large n b) (h : Page n v D B m) (hr : Regular n v)
    (hk : Runs m s B t (BSV2.Bundle.cap n) e) (hd : Runs m s B r D g) :
    Runs m s B (t+r+2+chooseTime n) (cutRank n v) (pivotE e g) :=
  (Expr.call_ok (.cons hk (.cons hd .nil))
    (choose_ok (s:=frame s [BSV2.Bundle.cap n,D]) l h hr rfl rfl)).mono (by omega)

end BSV2.RAM.Packets
