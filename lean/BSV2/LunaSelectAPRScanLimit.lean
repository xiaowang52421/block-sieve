import BSV2.LunaSelectAPRSize
import BSV2.RAMDiscoverBase

/-! Compute the smaller search cutoff with the ordinary word instructions. -/
namespace BSV2.RAM
open Expr Cost
variable {n B : ℕ}

def tightLimitE : Expr :=
  save (op .add (reg 1) (lit 1))
    (save computeCeil (op .shl (lit 1)
      (op .mul (lit 112) (op .mul (reg 3) (reg 0)))))

theorem sharpLimit_fits (h : ell n^3 < H n ∧ 113 ≤ ell n)
    (hn : 0<n) (hB : (n+2)^3 ≤ B) : sharpLimit n ≤ B := by
  have he : 14*Primes.span (ell n) ≤ ell n^3 := by
    calc
      _ = 112*ell n*Primes.bits (ell n) := by unfold Primes.span; ring
      _ ≤ 112*ell n*ell n := by
        apply Nat.mul_le_mul_left
        unfold Primes.bits
        have := Nat.log_lt_self 2 (ell_pos n).ne'
        omega
      _ ≤ _ := by
        have hh := Nat.mul_le_mul_right ((ell n)^2) (show 112 ≤ ell n by omega)
        nlinarith only [hh]
  have hd : sharpLimit n ≤ limit n := Nat.pow_le_pow_right (by decide) he
  exact (Nat.mul_le_mul_left _ hd |>.trans (threshold_fits h.1 hn hB) |>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans)

theorem tightLimit_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3≤B)
    (hs : s 1 = ell n) (h : ell n^3 < H n ∧ 113 ≤ ell n) :
    Runs m s B (100*(ell n+1)) (sharpLimit n) tightLimitE := by
  have ht : ell n ≤ n+1 := (ell_le_height n).trans
    (Nat.succ_le_succ ((height_le hn).trans (Nat.sqrt_le_self n)))
  have hn2 : (n+2)^2 ≤ B := (Nat.pow_le_pow_right (by omega) (by decide : 2≤3)).trans hB
  have hb : n+1 ≤ B := by nlinarith
  have hc : 2*(ell n+1+1) ≤ B := by nlinarith
  have hd := sharpLimit_fits h hn hB
  have heq : 112*(ell n * Nat.clog 2 (ell n+1)) = 14*Primes.span (ell n) := by
    have hclog : Nat.clog 2 (ell n+1) = Nat.log 2 (ell n)+1 :=
      le_antisymm (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _))
        ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
          (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (ell_pos n).ne')))
    rw [hclog]
    unfold Primes.span Primes.bits
    ring
  have he : 112*(ell n * Nat.clog 2 (ell n+1)) ≤ B := by
    rw [heq]
    exact Nat.lt_two_pow_self.le.trans hd
  have hp : ell n * Nat.clog 2 (ell n+1) ≤ B :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<112)).trans he
  have hg : 0 < Nat.clog 2 (ell n+1) := Nat.clog_pos (by decide) (by have := ell_pos n; omega)
  have h112 : 112 ≤ B :=
    (Nat.le_mul_of_pos_right 112 (Nat.mul_pos (ell_pos n) hg)).trans he
  have hcl : Nat.clog 2 (ell n+1) ≤ ell n+1 := clog_le _
  have ha : s 1 ≤ B := by rw [hs]; omega
  have a : Runs m s B 1 (ell n) (reg 1) := by rw [← hs]; exact reg_ok m 1 ha
  have b := op_ok .add a (lit_ok m s (show 1 ≤ B by omega)) (show ell n+1 ≤ B by omega)
  let v := push (push s (ell n+1)) (Nat.clog 2 (ell n+1))
  have c := ceil_ok m s (n:=ell n+1) (B:=B) hc
  have d3 : Runs m v B 1 (ell n) (reg 3) := by
    have hv : v 3 = ell n := hs
    rw [← hv]
    exact reg_ok m 3 (s:=v) (B:=B) (by rw [hv]; omega)
  have d0 : Runs m v B 1 (Nat.clog 2 (ell n+1)) (reg 0) :=
    reg_ok m 0 (s:=v) (B:=B) (by change Nat.clog 2 (ell n+1) ≤ B; omega)
  have e := op_ok .mul d3 d0 hp
  have f := op_ok .mul (lit_ok m v h112) e he
  have hg' : 1 <<< (112*(ell n * Nat.clog 2 (ell n+1))) ≤ B := by
    rw [Nat.one_shiftLeft,heq]
    exact hd
  have g := op_ok .shl (lit_ok m v (show 1 ≤ B by omega)) f hg'
  change Runs m v B _ (1 <<< (112*(ell n * Nat.clog 2 (ell n+1)))) _ at g
  rw [Nat.one_shiftLeft,heq] at g
  change Runs m v B _ (sharpLimit n) _ at g
  exact (save_ok b (save_ok c g)).mono (by
    simp only [Op.time]
    have := ell_pos n
    omega)

end BSV2.RAM




