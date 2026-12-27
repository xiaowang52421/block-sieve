import BSV2.BundleCore

/-! Deriving the split, lengths and padded depth from an actual page.
The common parameters in sample are shared across products. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open Boundary (tau tau_pos)
variable {n b v D B a r w x y : ℕ} {m : Mem}

def sample (s : Mem) (n b v D x y a r w : ℕ) :=
  frame s [x,tau v,D,v,n,n.sqrt,H n,ell n,BSV2.Bundle.cap n,step n,bits n,y,a,r,w,b,h n,order n,
    radix n,stackBase n w]

def sized (s : Mem) (n v : ℕ) :=
  frame s [rows n v,rounds (rootCount n v),rootCount n v,mult n v,cutRank n v]

def setup (c : Cmd) :=
  Cmd.save (pivotE (reg 8) (reg 2))
    (.save (Prefix.fieldE 1 (reg 0))
      (.save (op .div (reg 3) (reg 0))
        (.save computeCeil (.save (op .shl (lit 1) (reg 0)) c))))

def setupTime (n : ℕ) := 40+chooseTime n+240*h n

theorem Zone.setup_ok {c : Cmd} {u : Mem} {t : ℕ}
    (z : Zone n b v D a r w B) (hp : Factors.Book m D v v) (s : Mem)
    (hc : Cmd.Runs m (sized (sample s n b v D x y a r w) n v) B t u c) :
    Cmd.Runs m (sample s n b v D x y a r w) B (setupTime n+t) u (setup c) := by
  let f := sample s n b v D x y a r w
  let g := push f (cutRank n v)
  let j := push g (mult n v)
  let l := push j (rootCount n v)
  let k := push l (rounds (rootCount n v))
  have ht := z.fit.asPage hp
  have hd := z.fit.page
  have hl := z.fit.cap_bound
  have hv := z.fit.reg.length_bound n
  have hr := z.fit.reg.rows_bound
  have hw := z.fit.size
  have hn := z.fit.n_le
  have hb := low z.fit.word
  unfold radix at hb
  have P := slot_ok m 2 (s:=f) (x:=D) rfl (by omega : D≤B)
  have K := slot_ok m 8 (s:=f) (x:=BSV2.Bundle.cap n) rfl (by omega : BSV2.Bundle.cap n≤B)
  have C := pivot_ok z.fit.large ht z.fit.reg K P
  have I := slot_ok m 0 (s:=g) (x:=cutRank n v) rfl (result_le C)
  have M : Runs m g B 10 (mult n v) (Prefix.fieldE 1 (reg 0)) :=
    ht.count rfl I (cutRank_le n v)
  have hf := front_cut n z.fit.reg.pos
  have hm : 0 < mult n v := tau_pos hf.left
  have hx : tau v ≤ n := (Nat.card_divisors_le_self _).trans z.fit.reg.le
  have T := slot_ok m 3 (s:=j) (x:=tau v) rfl (by omega : tau v≤B)
  have Y := slot_ok m 0 (s:=j) (x:=mult n v) rfl (result_le M)
  have V := div_ok T Y hm
  rw [show tau v / mult n v = rootCount n v by
    rw [hf.tau_eq]; exact Nat.mul_div_cancel_left _ hm] at V
  have H := ceil_ok m j (by have := z.fit.large.high; omega : 2*(rootCount n v+1)≤B)
  have R := exp_ok (slot_ok m 0 (s:=k) (x:=rounds (rootCount n v)) rfl (result_le H))
    (by change rows n v ≤ B; omega)
  have he := depth_le (hf.root_bound z.fit.reg.toOrdinary)
  change rounds (rootCount n v) ≤ 30*h n at he
  unfold rounds at he
  exact (Cmd.save_ok C (Cmd.save_ok M (Cmd.save_ok V (Cmd.save_ok H (Cmd.save_ok R hc))))).mono
    (by unfold setupTime; omega)

end BSV2.RAM.Packets
