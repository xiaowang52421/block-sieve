import BSV2.BundleSetup

/-! Computation of the power delimiting a row and of all derived
addresses. The body needs no split or length advice. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D B a r w x y : ℕ} {m u : Mem} {F G : ℕ → ZMod b}

def baseE := op .shl (lit 1) (op .mul (reg 15) (op .mul (reg 14) (reg 3)))
def jump (j : ℕ) := op .add (reg 19) (op .mul (lit j) (reg 0))
def launch := [reg 7,reg 24,reg 9,reg 10,reg 23,reg 14,op .add (reg 12) (lit 1),reg 15,
  reg 4,reg 3,baseE,reg 2,reg 0,reg 21,reg 22,reg 1,reg 5,reg 16,reg 17,reg 18,reg 19,
  op .add (reg 19) (reg 0),jump 2,jump 4]

def ready (s : Mem) (n b v D x y a r w : ℕ) := sized (sample s n b v D x y a r w) n v

theorem Zone.base_run (z : Zone n b v D a r w B) (s : Mem)
    (M : Runs m s B 1 (step n) (reg 14)) (L : Runs m s B 1 (bits n) (reg 15))
    (U : Runs m s B 1 (mult n v) (reg 3)) :
    Runs m s B 7 (rowBase n v) baseE := by
  have hS := span_le (front_fit z.fit.large v)
  have hp := Nat.mul_le_mul_left (bits n) hS
  have h₁ := z.fit.large.packed
  have h₂ := z.fit.large.slots_le
  have hb := z.fit.cap_bound
  have hn := z.fit.n_le
  have hR := z.fit.params
  have X : Runs m s B 3 (span n (front n v)) (op .mul (reg 14) (reg 3)) :=
    mul_ok M U (by change span n (front n v) ≤ B; omega)
  rw [rowBase,base,← pow_mul]
  exact exp_ok (mul_ok L X (by omega))
    (by rw [pow_mul]; exact hR.2.2.1.trans (hR.2.2.2.trans (by omega)))

set_option maxHeartbeats 600000 in
theorem Zone.launch_ok [NeZero b] {mode : Bool} {c : Cmd} {t : ℕ} (z : Zone n b v D a r w B)
    (d : Data mode n v D x y a r F G m) (s : Mem)
    (hc : Cmd.Runs m (panel (ready s n b v D x y a r w) n v D x y a r w) B t u c) :
    Cmd.Runs m (ready s n b v D x y a r w) B (66+t) u (.call launch c) := by
  let f := ready s n b v D x y a r w
  have ha := z.cells
  have hr := z.trim
  have hd := z.page
  have hw := z.addresses
  have hy := d.before
  have hb := z.fit.cap_bound
  have hn := z.fit.n_le
  have hl := z.fit.size
  have hs := z.fit.params
  have hm := z.fit.reg.length_bound n
  have ht := z.fit.reg.rows_bound
  have hi := (cutRank_le n v).trans (z.fit.asPage d.book).depth
  have hx := supplied_le (B:=B) d.first z.fit.large (by omega) (by omega)
  have hu := Nat.sqrt_le_self n
  have hv := order_le n
  have hh : h n ≤ H n := clog_le _
  have hq : rounds (rootCount n v) ≤ rootCount n v := clog_le _
  have A0 := slot_ok m 7 (s:=f) (x:=D) rfl (by omega : D≤B)
  have A1 := slot_ok m 24 (s:=f) (x:=stackBase n w) rfl (by omega : stackBase n w≤B)
  have A2 := slot_ok m 9 (s:=f) (x:=n) rfl (by omega : n≤B)
  have A3 := slot_ok m 10 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have A4 := slot_ok m 23 (s:=f) (x:=radix n) rfl (low z.fit.word)
  have A5 := slot_ok m 14 (s:=f) (x:=step n) rfl (by omega : step n≤B)
  have A6 := slot_ok m 12 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have A7 := slot_ok m 15 (s:=f) (x:=bits n) rfl (by omega : bits n≤B)
  have A8 := slot_ok m 4 (s:=f) (x:=cutRank n v) rfl (by omega : cutRank n v≤B)
  have A9 := slot_ok m 3 (s:=f) (x:=mult n v) rfl (by omega : mult n v≤B)
  have A11 := slot_ok m 2 (s:=f) (x:=rootCount n v) rfl (by omega : rootCount n v≤B)
  have A12 := slot_ok m 0 (s:=f) (x:=rows n v) rfl (by omega : rows n v≤B)
  have A13 := slot_ok m 21 (s:=f) (x:=h n) rfl (by omega : h n≤B)
  have A14 := slot_ok m 22 (s:=f) (x:=order n) rfl (by omega : order n≤B)
  have A15 := slot_ok m 1 (s:=f) (x:=rounds (rootCount n v)) rfl (by omega : rounds (rootCount n v)≤B)
  have A16 := slot_ok m 5 (s:=f) (x:=x) rfl (hx)
  have A17 := slot_ok m 16 (s:=f) (x:=y) rfl (by omega : y≤B)
  have A18 := slot_ok m 17 (s:=f) (x:=a) rfl (by omega : a≤B)
  have A19 := slot_ok m 18 (s:=f) (x:=r) rfl (by omega : r≤B)
  have A20 := slot_ok m 19 (s:=f) (x:=w) rfl (by omega : w≤B)
  have E := add_ok A6 (lit_ok _ _ (by omega : 1≤B)) hb.2.2
  have A10 := z.base_run f A5 A7 A9
  have A21 := add_ok A20 A12 (by change second n v w≤B; omega)
  have A22 := add_ok A20 (mul_ok (lit_ok _ _ (by omega : 2≤B)) A12
    (by have hh : w+2*rows n v≤B := by change result n v w ≤ B; omega
        omega)) (by change result n v w≤B; omega)
  have A23 := add_ok A20 (mul_ok (lit_ok _ _ (by omega : 4≤B)) A12
    (by have hh : w+4*rows n v≤B := by change workBase n v w ≤ B; omega
        omega)) (by change workBase n v w≤B; omega)
  have A : Args m f B 66 [D,stackBase n w,n,n.sqrt,radix n,step n,ell n+1,bits n,cutRank n v,
      mult n v,rowBase n v,rootCount n v,rows n v,h n,order n,rounds (rootCount n v),
      x,y,a,r,w,second n v w,result n v w,workBase n v w] launch := by
    exact .cons A0 (.cons A1 (.cons A2 (.cons A3 (.cons A4 (.cons A5 (
      .cons E (.cons A7 (.cons A8 (.cons A9 (.cons A10 (.cons A11 (
      .cons A12 (.cons A13 (.cons A14 (.cons A15 (.cons A16 (.cons A17 (
      .cons A18 (.cons A19 (.cons A20 (.cons A21 (.cons A22 (.cons A23 (.nil))))))))))))))))))))))))
  exact Cmd.call_ok A hc

def ordinary (mode : Bool) := setup (.call launch (core mode))
def ordinaryTime (n v : ℕ) := setupTime n+(66+coreTime n v)
theorem Zone.ordinary_ok [NeZero b] {mode : Bool} (z : Zone n b v D a r w B)
    (d : Data mode n v D x y a r F G m) (s : Mem) :
    ∃ u, Cmd.Runs m (sample s n b v D x y a r w) B (ordinaryTime n v) u (ordinary mode) ∧
      Done n v a w F G m u := by
  obtain ⟨u,U,hu⟩ := z.core_ok d (ready s n b v D x y a r w)
  exact ⟨u,z.setup_ok d.book s (z.launch_ok d s U),hu⟩

end BSV2.RAM.Packets
