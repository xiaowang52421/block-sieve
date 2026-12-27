import BSV2.BundleArena

/-! Passing the parameters of one convolution to its four stages. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D B a r w x y i j d o q : ℕ} {m s : Mem}

def panel (s : Mem) (n v D x y a r w : ℕ) :=
  frame s [D,stackBase n w,n,n.sqrt,radix n,step n,ell n+1,bits n,cutRank n v,mult n v,
    rowBase n v,rootCount n v,rows n v,h n,order n,rounds (rootCount n v),x,y,a,r,w,
    second n v w,result n v w,workBase n v w]

def toSheet (i j : ℕ) (e : Expr) :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10,reg 11,
    reg i,reg j,e,reg 12]

def toJob := [reg 14,reg 13,reg 15,reg 12,reg 20,reg 21,reg 22,reg 23]

theorem Zone.sheet_call {e : Expr} {c : Cmd} {u : Mem} {t : ℕ}
    (z : Zone n b v D a r w B) (hp : Factors.Book m D v v)
    (hi : panel s n v D x y a r w i=d) (hj : panel s n v D x y a r w j=o)
    (hd : d≤B) (ho : o≤B) (he : Runs m (panel s n v D x y a r w) B 1 q e)
    (hc : Cmd.Runs m (sheet (panel s n v D x y a r w) n v D (stackBase n w) d o q) B t u c) :
    Cmd.Runs m (panel s n v D x y a r w) B (32+t) u (.call (toSheet i j e) c) := by
  let f := panel s n v D x y a r w
  have hh := z.fit.n_le
  have hl := z.fit.page
  have hs := z.fit.right
  have hm := Nat.sqrt_le_self n
  have ht := z.fit.params
  have hk := (cutRank_le n v).trans (z.fit.asPage hp).depth
  have hu := z.fit.reg.length_bound n
  have hv := z.fit.reg.rows_bound
  have hw := z.fit.size
  have H : Args m f B 32 [D,stackBase n w,n,n.sqrt,radix n,step n,ell n+1,bits n,
      cutRank n v,mult n v,rowBase n v,rootCount n v,d,o,q,rows n v] (toSheet i j e) := by
    have A0 := slot_ok m 0 (s:=f) (x:=D) rfl (by omega : D≤B)
    have A1 := slot_ok m 1 (s:=f) (x:=stackBase n w) rfl (by omega : stackBase n w≤B)
    have A2 := slot_ok m 2 (s:=f) (x:=n) rfl (by omega : n≤B)
    have A3 := slot_ok m 3 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
    have A4 := slot_ok m 4 (s:=f) (x:=radix n) rfl (low z.fit.word)
    have A5 := slot_ok m 5 (s:=f) (x:=step n) rfl (by omega : step n≤B)
    have A6 := slot_ok m 6 (s:=f) (x:=ell n+1) rfl (z.fit.cap_bound.2.2)
    have A7 := slot_ok m 7 (s:=f) (x:=bits n) rfl (by omega : bits n≤B)
    have A8 := slot_ok m 8 (s:=f) (x:=cutRank n v) rfl (by omega : cutRank n v≤B)
    have A9 := slot_ok m 9 (s:=f) (x:=mult n v) rfl (by omega : mult n v≤B)
    have A10 := slot_ok m 10 (s:=f) (x:=rowBase n v) rfl (by omega : rowBase n v≤B)
    have A11 := slot_ok m 11 (s:=f) (x:=rootCount n v) rfl (by omega : rootCount n v≤B)
    have K := slot_ok m 12 (s:=f) (x:=rows n v) rfl (by omega : rows n v≤B)
    exact .cons A0 (.cons A1 (.cons A2 (.cons A3 (.cons A4 (.cons A5 (.cons A6 (.cons A7 (.cons A8 (.cons A9 (.cons A10 (.cons A11 (.cons (slot_ok _ i hi hd) (.cons (slot_ok _ j hj ho) (.cons he (.cons K .nil)))))))))))))))
  exact Cmd.call_ok H hc

theorem Zone.job_args (z : Zone n b v D a r w B) (m s : Mem) (x y : ℕ) :
    Args m (panel s n v D x y a r w) B 16
      [order n,h n,rounds (rootCount n v),rows n v,w,second n v w,result n v w,
        workBase n v w] toJob := by
  let f := panel s n v D x y a r w
  have hl := z.fit.cap_bound.2.1
  have hs := order_le n
  have hh : h n ≤ H n := clog_le _
  have hq : rounds (rootCount n v) ≤ rootCount n v := clog_le _
  have ht := z.addresses
  have hu := z.fit.size
  have hv := z.fit.reg.rows_bound
  have A0 := slot_ok m 14 (s:=f) (x:=order n) rfl (by omega : order n≤B)
  have A1 := slot_ok m 13 (s:=f) (x:=h n) rfl (by omega : h n≤B)
  have A2 := slot_ok m 15 (s:=f) (x:=rounds (rootCount n v)) rfl (by omega : rounds (rootCount n v)≤B)
  have A3 := slot_ok m 12 (s:=f) (x:=rows n v) rfl (by omega : rows n v≤B)
  have A4 := slot_ok m 20 (s:=f) (x:=w) rfl (by omega : w≤B)
  have A5 := slot_ok m 21 (s:=f) (x:=second n v w) rfl (by omega : second n v w≤B)
  have A6 := slot_ok m 22 (s:=f) (x:=result n v w) rfl (by omega : result n v w≤B)
  have A7 := slot_ok m 23 (s:=f) (x:=workBase n v w) rfl (by omega : workBase n v w≤B)
  exact .cons A0 (.cons A1 (.cons A2 (.cons A3 (.cons A4 (.cons A5 (.cons A6 (.cons A7 .nil)))))))

end BSV2.RAM.Packets
