import BSV2.LambdaDesign
import BSV2.DiscoveryMaximal

/-! The fast startup and the short search are paid for by a polynomial
in the actual parameters of the extension. The search keeps the last
successful index, which is why its cutoff is at most twice that index. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

variable [Fact p.Prime]

theorem start_short {q : Cmd} {B t : ℕ} {w : Mem}
    (hn : 0<n) (hb : (n+2)^3 ≤ B)
    (h : Cmd.Runs 0 (push (registers n S) 0) B t w q) :
    Cmd.Runs 0 (input n S) B (tightSetupTime n + 3 + t) w (start fastRoot q) := by
  let v := push (input n S) n.sqrt
  let u := push v (H n)
  have a := fastRoot_ok 0 (push 0 S) hn hb
  have b := height_ok 0 (input n S) hn hb
  have c := ell_ok 0 v hn hb
  have d := cube_ok 0 u hn hb
  have e := tight_scan_all_ok 0 (input n S) hn hb
  have f := Expr.lit_ok 0 (registers n S) (Nat.zero_le B)
  have j := Cmd.save_ok a (Cmd.save_ok b (Cmd.save_ok c
    (Cmd.save_ok (Expr.save_ok d e) (Cmd.save_ok f h))))
  apply j.mono
  unfold tightSetupTime
  omega

theorem short_local (x : Request p) :
    tightSetupTime x.n + 3 ≤ localSize p x.n ^ 6 := by
  have hL := x.ok.smooth.1
  have he := (Seed.rank_bounds (p:=p) hL).1
  have hh : 2 ≤ H x.n :=
    Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1<2)
      ((by decide : 2^1 ≤ 32).trans (x.ok.resolution.1.trans x.ok.resolution.2.1)))
  have hs : tightSetupTime x.n ≤ localSize p x.n ^ 4 := tight_time_local he hh hL
  have ha := (local_factors x).1
  have hb := Nat.pow_le_pow_left ha 2
  have hc := Nat.pow_le_pow_left ha 4
  rw [show (6:ℕ)=4+2 from rfl,pow_add]
  nlinarith only [hs,hb,hc]

theorem poly_add {k t u R Q : ℕ} (hR : 2 ≤ R) (hu : 0 < u)
    (ht : t ≤ R^6) (hq : Q ≤ u*R^k) :
    t+Q ≤ u*R^(max 6 k+1) := by
  have h₁ : t ≤ u*R^(max 6 k) :=
    (ht.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))).trans
      (Nat.le_mul_of_pos_left _ hu)
  have h₂ : Q ≤ u*R^(max 6 k) := hq.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  rw [pow_succ,← mul_assoc]
  exact (Nat.add_le_add h₁ h₂).trans ((two_mul _).symm.le.trans
    (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hR))

theorem short_program {r k : ℕ} {q : Cmd} {x : Request p} {u : ℕ} {w : Mem}
    (hu : 0<u) (h : Cmd.Runs 0 (push (registers x.n x.S) 0) ((x.n+2)^r)
      (u * localSize p x.n ^ k) w q) :
    Cmd.Runs 0 (input x.n x.S) (2^wordBits x.n (r+3)-1)
      (u*localSize p x.n^(max 6 k+1)) w (start fastRoot q) := by
  have hn : 0<x.n := (((by decide : 1≤32).trans x.ok.resolution.1).trans
    x.ok.resolution.2.1).trans (Nat.sqrt_le_self _)
  have hfit (j : ℕ) (hj : j≤r+3) : (x.n+2)^j ≤ 2^wordBits x.n (r+3)-1 :=
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_sub_one_of_lt (word_fits _ (by omega)))
  exact (start_short hn (hfit 3 (by omega)) (h.expand (hfit r (by omega)))).mono
    (poly_add (local_factors x).1 hu (short_local x) le_rfl)

end BSV2.RAM.Gen.LambdaTable
