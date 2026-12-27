import BSV2.LambdaCost
import BSV2.LambdaSearch

/-! Input initialization for the standalone coefficient table. The machine starts with zeroed memory and registers n,S. The search for the actual smooth parameter is included in setupTime. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

def Root (r : Expr) := ∀ (m s : Mem) {n B : ℕ}, 0<n → (n+2)^3 ≤ B →
  Expr.Runs m (push s n) B (1000*(H n+1)^2) n.sqrt r

def start (r : Expr) (q : Cmd) : Cmd :=
  .save r (.save computeHeight (.save computeEll
    (.save (.save computeCube scanCore) (.save (.lit 0) q))))

theorem start_ok {r : Expr} (hr : Root r) {q : Cmd} {B t : ℕ} {w : Mem}
    (hn : 0<n) (hb : (n+2)^3 ≤ B)
    (h : Cmd.Runs 0 (push (registers n S) 0) B t w q) :
    Cmd.Runs 0 (input n S) B (setupTime n + t) w (start r q) := by
  let v := push (input n S) n.sqrt
  let u := push v (H n)
  have a := hr 0 (push 0 S) hn hb
  have b := height_ok 0 (input n S) hn hb
  have c := ell_ok 0 v hn hb
  have d := cube_ok 0 u hn hb
  have e := scan_core_ok 0 (input n S) hn hb
  have f := Expr.lit_ok 0 (registers n S) (Nat.zero_le B)
  have j := Cmd.save_ok a (Cmd.save_ok b (Cmd.save_ok c
    (Cmd.save_ok (Expr.save_ok d e) (Cmd.save_ok f h))))
  apply j.mono
  unfold setupTime
  nlinarith only [ell_le_height n, Nat.zero_le (H n)]

variable [Fact p.Prime]
noncomputable section

def total (p k n S : ℕ) [Fact p.Prime] :=
  setupTime n + Seed.period n p (parameter n) S * localSize p n ^ k

def Writes (p d c k : ℕ) [Fact p.Prime] (q : Cmd) :=
  ∀ (x : Request p), ∃ w,
    Cmd.Runs 0 (input x.n x.S) (2^wordBits x.n c-1) (total p k x.n x.S) w q ∧
    ArrayAt w 0 (weightSize p d x.n (parameter x.n) x.S) (weights x.ok d)

theorem of_root (p d : ℕ) [Fact p.Prime] {r : Expr} (hr : Root r) :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧ Writes p d c k q := by
  obtain ⟨q,k,hq⟩ := emit p d
  refine ⟨k+3,15+4*k,start r q,by omega,fun x => ?_⟩
  obtain ⟨w,hw,ha⟩ := hq x
  have hn : 0<x.n := (((by decide : 1≤32).trans x.ok.resolution.1).trans
    x.ok.resolution.2.1).trans (Nat.sqrt_le_self _)
  have hfit (j : ℕ) (hj : j≤k+3) : (x.n+2)^j ≤ 2^wordBits x.n (k+3)-1 :=
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_sub_one_of_lt (word_fits _ (by omega)))
  exact ⟨w,start_ok hr hn (hfit 3 (by omega)) (hw.expand (hfit k (by omega))),ha⟩

end

end BSV2.RAM.Gen.LambdaTable
