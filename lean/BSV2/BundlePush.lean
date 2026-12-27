import BSV2.BundlePage

/-! The push operation replaces precisely the top of the old stack
with all the children, in ascending exponent order. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open Prefix (prevIx primeE powerE jumpE jump)
variable {n b v D p B q t : ℕ} {m s w : Mem} {u : Node} {f : Forest} {rev : Bool}

def sizeE := op .add powerE (lit 1)
def destE := op .add (op .add (reg 6) (lit 1)) (reg 5)
def splitArgs : List Expr := [reg 10,prevIx,reg 1,reg 2,primeE,powerE,jumpE,destE,sizeE,reg 6,reg 5]
def loading (s : Mem) (n v p q : ℕ) (u : Node) :=
  childRegs (frame s [p,q]) n v u (p+1+q)
def splitCmd (rev : Bool) := Cmd.call splitArgs
  (.seq (expand rev) (.store (reg 9) (op .add (reg 10) (reg 8))))

theorem split_args (s : Mem) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hu : Node.Sound n v u) (he : 0<u.level) (hq : q<2*n) :
    Args m (inside s n D p q u) B 74
      [radix n,u.level-1,u.tail,u.shift,prime v u.level,exponent v u.level,
        jump n v (u.level-1),p+1+q,Node.arity v u,p,q] splitArgs := by
  let r := inside s n D p q u
  have hl := h.n_le
  have hr := h.right
  unfold room at hr
  have hw := low h.word
  have hb : 3*n ≤ B := by unfold radix at hw; omega
  have hh := h.asPage hp
  have ht := h.large.step_le.trans (h.large.slots_le.trans
    ((height_le (Nat.sqrt_pos.mp h.large.sqrt_pos)).trans (Nat.sqrt_le_self _)))
  obtain ⟨hi,hc,hx⟩ := hu.bounds h.large h.reg.le
  have I := slot_ok m 0 (s:=r) (x:=u.level) rfl (by omega : u.level ≤ B)
  have O := lit_ok m r (by omega : 1 ≤ B)
  have R := sub_ok I O
  have J := slot_ok m 5 (s:=r) (x:=q) rfl (by omega : q ≤ B)
  have K := slot_ok m 6 (s:=r) (x:=p) rfl (by omega : p ≤ B)
  have Y := add_ok (add_ok K O (by omega)) J (by omega)
  have L := slot_ok m 10 (s:=r) (x:=radix n) rfl hw
  have X := slot_ok m 2 (s:=r) (x:=u.shift) rfl (by omega : u.shift ≤ B)
  have C := slot_ok m 1 (s:=r) (x:=u.tail) rfl (by omega : u.tail ≤ B)
  have T := slot_ok m 11 (s:=r) (x:=step n) rfl (by omega : step n ≤ B)
  have hd := hu.depth
  have hm : u.level-1 ≤ degree v := by omega
  have hh' := h.hop hu he
  unfold jump span at hh'
  have G := add_ok (mul_ok T (hh.count rfl R hm) (by omega)) O (by omega)
  obtain ⟨_,hp',ha,_⟩ := h.facts hu he
  have P := hh.field rfl I hd (by decide : 2<4) (Prefix.book_row hp hh.pos hd).prime hp'
  have A := hh.field rfl I hd (by decide : 3<4) (Prefix.book_row hp hh.pos hd).exponent ha
  have N := add_ok A O (by omega)
  exact .cons L (.cons R (.cons C (.cons X (.cons P (.cons A (.cons G
    (.cons Y (.cons N (.cons K (.cons J .nil))))))))))

theorem stack_push (ht : Stack n p (q+1) f m)
    (hk : Keeps (p+1+q) (Node.arity v (f q)) m w)
    (hw : ArrayAt w (p+1+q) (Node.arity v (f q))
      (fun j => pack n (Node.kid rev n v (f q) j))) :
    Stack n p (q+Node.arity v (f q)) (spawn rev n v q f)
      (write w p (q+Node.arity v (f q))) := by
  refine ⟨ite_eq_left rfl,fun i hi => ?_⟩
  simp only [write,spawn,ite_eq_right (by omega : p+1+i ≠ p)]
  split
  · next he =>
    rw [hk _ (Or.inl (by omega)),ht.2 _ (by omega)]
  · have H := hw (i-q) (by omega)
    rw [show p+1+q+(i-q)=p+1+i by omega] at H
    exact H

end BSV2.RAM.Packets
