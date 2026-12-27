import BSV2.RAMBalance

/-! A fixed rational shift and its executable resolution selector. -/
namespace BSV2.RAM.Rational
open Expr Cost
variable {n a d B i : ℕ} {m s : Mem}

def groupE (a d i : ℕ) : Expr :=
  op .shl (lit 1) (op .div (op .mul (floorE i) (lit a)) (lit d))

def selectE (a d : ℕ) : Expr :=
  Expr.branch (reg 0)
    (Expr.save computeRoot (Expr.save computeHeight
      (Expr.save (groupE a d 0) (roundUp (reg 2) (reg 0))))) (lit 0)

theorem group_ok (m : Mem) (hd : 0 < d) (ha : a ≤ d)
    (hi : s i = H n) (hh : 2*(H n+2) ≤ B)
    (haB : a ≤ B) (hdB : d ≤ B) (hp : H n*a ≤ B) :
    Runs m s B (8*Nat.log 2 (H n)+32) (groupSize n a d) (groupE a d i) := by
  have h := floor_ok m hi (H_pos n) hh
  have hp' := (Nat.mul_le_mul_right a (Nat.log_le_self 2 (H n))).trans hp
  have h' := mul_ok h (lit_ok m s haB) hp'
  have h'' := div_ok h' (lit_ok m s hdB) hd
  have he : 2^(Nat.log 2 (H n)*a/d) ≤ B :=
    (group_le_height n hd ha).trans (by omega)
  change Runs m s B _ (2^(Nat.log 2 (H n)*a/d)) _
  exact (exp_ok h'' he).mono (by omega)

theorem select_ok (m s : Mem) (hi : s 0 = n) (hd : 0 < d) (ha : a ≤ d)
    (hB : (n+2)^3 ≤ B) (hh : 2*(H n+2) ≤ B)
    (haB : a ≤ B) (hdB : d ≤ B) (hp : H n*a ≤ B)
    (hroom : 2*n+2 ≤ B) :
    Runs m s B (200*(n.sqrt+1)) (balanced n a d) (selectE a d) := by
  have hnB : n ≤ B := by omega
  have t : Runs m s B 1 n (reg 0) := by
    rw [← hi]
    exact reg_ok m 0 (hi.le.trans hnB)
  by_cases hn : n = 0
  · have hz : Runs m s B 1 0 (reg 0) := by simpa [hn] using t
    have h : Runs m s B 3 0 (selectE a d) := by
      unfold selectE
      exact no_ok hz _ (lit_ok _ _ (by omega))
    have he : balanced n a d = 0 := by
      rw [hn]
      have hg := group_pos 0 a d
      unfold balanced
      simp only [Nat.sqrt_zero, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [he]
    exact h.mono (by omega)
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hm := Nat.sqrt_le_self n
    have hH : H n ≤ n := (height_le hn').trans hm
    have hD : groupSize n a d ≤ n := (group_le_height n hd ha).trans hH
    have hroot : (n+1)^2 ≤ B :=
      (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) 2).trans
        ((Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 3)).trans hB)
    let s' := fun i => s (i+1)
    have hs : push s' n = s := by
      funext i
      cases i with
      | zero => exact hi.symm
      | succ i => rfl
    have root : Runs m s B (14*n.sqrt+15) n.sqrt computeRoot := by
      rw [← hs]
      exact root_ok m s' hroot
    have height := height_ok m s hn' hB
    let v := push (push s n.sqrt) (H n)
    have gr := group_ok (m:=m) (s:=v) (i:=0) hd ha rfl hh haB hdB hp
    have R := round_up_ok
      (reg_ok m 2 (s:=push v (groupSize n a d)) (show n.sqrt ≤ B by omega))
      (reg_ok m 0 (s:=push v (groupSize n a d)) (show groupSize n a d ≤ B by omega))
      (group_pos n a d) (show n.sqrt+groupSize n a d ≤ B by omega)
    have ht := yes_ok t hn (save_ok root (save_ok height (save_ok gr R))) (lit 0)
    unfold selectE
    exact ht.mono (by
      have hl := Nat.log_le_self 2 (H n)
      have he := height_le hn'
      omega)

end BSV2.RAM.Rational


