import BSV2.RAMLookupTables
import BSV2.LunaSelectMid

namespace BSV2.RAM.Lookup
open Expr Grid
variable {s : Mem} {i j B d N : ℕ}

theorem midpoint_bound (N r : ℕ) : midpointSum N (N+r) ≤ 2*N^3*r := by
  induction r with
  | zero => simp [midpointSum_zero]
  | succ r ih =>
    rw [Nat.add_succ,midpointSum_succ (by omega : N ≤ N+r),Nat.mul_succ]
    exact Nat.add_le_add ih (Nat.div_le_self ..)

theorem midpoint_room (N r : ℕ) (hr : r ≤ N) : midpointSum N (N+r) ≤ (N+2)^6 := by
  have h : 2*N^4 ≤ (N+2)^5 := by
    calc
      2*N^4 = N^4*2 := by ring
      _ ≤ (N+2)^4*(N+2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (N+2)^5 := (pow_succ ..).symm
  calc
    midpointSum N (N+r) ≤ 2*N^3*r := midpoint_bound ..
    _ ≤ 2*N^4 := by rw [show 2*N^4 = 2*N^3*N by ring]; exact Nat.mul_le_mul_left _ hr
    _ ≤ (N+2)^5 := h
    _ ≤ (N+2)^6 := Nat.pow_le_pow_right (by omega) (by decide)

theorem midpoint_num_room (N : ℕ) : 2*N^3 ≤ (N+2)^6 := by
  calc
    2*N^3 = N^3*2 := by ring
    _ ≤ (N+2)^3*(N+2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    _ = (N+2)^4 := (pow_succ ..).symm
    _ ≤ (N+2)^6 := Nat.pow_le_pow_right (by omega) (by decide)

def midCell (i j : ℕ) : Expr :=
  let p := op .sub (reg 0) (lit 1)
  let n := reg (j+2)
  let num := op .mul (lit 2) (op .mul (op .mul n n) n)
  let den := op .add (op .mul (lit 2) (op .add n p)) (lit 1)
  branch (reg 0) (op .add (indexE (i+2) p) (op .div num den)) (lit 0)

def midSums (i j : ℕ) := tabulate i j (midCell i j)

theorem mid_sums_ok (m : Mem) (ha : d+(N+1) ≤ B) (hb : (N+2)^6 ≤ B)
    (hd : s i = d) (hn : s j = N) :
    ∃ w, Cmd.Runs m s B (7+(N+1)*107) w (midSums i j) ∧
      Keeps d (N+1) m w ∧ ArrayAt w d (N+1) (fun r => midpointSum N (N+r)) := by
  have hsmall : (N+2)^2 ≤ B := (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)).trans hb
  have hnum : 2*N^3 ≤ B := (midpoint_num_room N).trans hb
  have hnB : N ≤ B := by nlinarith
  have htwo : 2 ≤ B := by nlinarith
  have hsq : N*N ≤ B := by
    exact (show N*N ≤ (N+2)^2 by nlinarith).trans hsmall
  have hcub : N*N*N ≤ B := by
    rw [show N*N*N = N^3 by ring]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hnum
  have hnum' : 2*(N*N*N) ≤ B := by
    rw [show N*N*N = N^3 by ring]
    exact hnum
  refine tabulate_ok (t:=100) ha hd hn _ ?_
  intro r hr v hv
  let u := push (push s (N+1)) r
  have a := slot_ok v 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have b := slot_ok v (j+2) (s:=u) hn hnB
  rcases r with _|r
  · rw [show midpointSum N (N+0) = 0 by simpa using midpointSum_zero N]
    exact (no_ok a _ (lit_ok _ _ (Nat.zero_le _))).mono (by decide)
  · have p := sub_ok a (lit_ok _ _ (show 1 ≤ B by omega))
    rw [Nat.succ_sub_one] at p
    have hl : midpointSum N (N+r) ≤ B := (midpoint_room N r (by omega)).trans hb
    have l := index_ok (s:=u) (i:=i+2) (B:=B) (by omega : d+(r+1) ≤ B) hd hv p
      (Nat.lt_succ_self _) hl
    have sq' := mul_ok b b hsq
    have cube' := mul_ok sq' b hcub
    have num := mul_ok (lit_ok _ _ htwo) cube' hnum'
    have hsum := add_ok b p (show N+r ≤ B by
      have h : N+r ≤ (N+2)^2 := by nlinarith
      exact h.trans hsmall)
    have hden : 2*(N+r)+1 ≤ B := by
      have h : 2*(N+r)+1 ≤ (N+2)^2 := by nlinarith
      exact h.trans hsmall
    have den := add_ok (mul_ok (lit_ok _ _ htwo) hsum (by omega : 2*(N+r) ≤ B))
      (lit_ok _ _ (show 1 ≤ B by omega)) hden
    have term := div_ok num den (by omega : 0 < 2*(N+r)+1)
    rw [show N*N*N = N^3 by ring] at term
    have hc : midpointSum N (N+(r+1)) ≤ B := (midpoint_room N (r+1) hr).trans hb
    rw [show N+(r+1) = (N+r)+1 by omega,midpointSum_succ (by omega : N ≤ N+r)] at hc ⊢
    exact (yes_ok a (Nat.succ_ne_zero _) (add_ok l term hc) (lit 0)).mono (by decide)

end BSV2.RAM.Lookup
