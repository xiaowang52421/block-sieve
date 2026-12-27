import BSV2.AppendixAddresses

/-! Pack the caller's arguments once. The length word is the actual page
size, so no bound for the entire bank is needed here. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Expr
variable {m m' s : Mem} {P t v k d tag C dv dk : ℕ} {V K : Expr} {q : Cmd}

theorem spanTight_ok (hv : Expr.Runs m s P dv v V) (hk : Expr.Runs m s P dk k K)
    (h4 : 4 ≤ P) (hb : span v k+1 ≤ P) :
    Expr.Runs m s P (dv+3*dk+11) (span v k) (spanExpr V K) := by
  have hz : span v k ≤ P := by omega
  obtain ⟨hu,hn⟩ := span_ge v k
  have h : Expr.Runs m s P (1+(dk+1)) (2*2^k) (op .shl (lit 2) K) := by
    rw [← Nat.shiftLeft_eq]
    exact Expr.op_ok .shl (lit_ok _ _ (by omega)) hk
      (by rw [RAM.Op.run,Nat.shiftLeft_eq]; omega)
  have hl := Nat.le_mul_of_pos_right (v*(2*2^k)) (show 0<k+1 by omega)
  have ht := add_ok hk (lit_ok _ _ (show 1 ≤ P by omega)) (by omega : k+1 ≤ P)
  unfold span at hz
  exact (add_ok (mul_ok (lit_ok _ _ h4)
    (mul_ok (mul_ok hv h (by omega)) ht (by omega)) (by omega))
    h (by omega)).mono (by omega)

def widthExpr (d : ℕ) :=
  op .add (op .mul (lit d)
    (op .add (op .add (reg 5) (op .mul (lit 2) (reg 4))) (lit 2))) (lit 1)

def packArgs (d : ℕ) (q : Cmd) : Cmd :=
  .save (op .add (spanExpr (reg 2) (reg 1)) (lit 1))
    (.save (reg 4) (.save (op .add (reg 0) (reg 1))
      (.save (widthExpr d) (.save (reg 5) q))))

def packed (s : Mem) (t v k tag d : ℕ) :=
  let L := span v k+1
  let w := d*(v+2*k+2)+1
  push (push (push (push (push (args s t v k tag) L) t) (t+L)) w) k

theorem packArgs_ok (hd : 8 ≤ d) (hP : 4 ≤ P) (ht : t+(span v k+1) ≤ P)
    (hdP : d ≤ P) (hw : d*(v+2*k+2)+1 ≤ P)
    (hq : Cmd.Runs m (packed s t v k tag d) P C m' q) :
    Cmd.Runs m (args s t v k tag) P (256+C) m' (packArgs d q) := by
  let a := args s t v k tag
  let L := span v k+1
  let w := d*(v+2*k+2)+1
  have hi : v+2*k+2 ≤ P := by
    have := Nat.le_mul_of_pos_left (v+2*k+2) (show 0 < d by omega)
    omega
  have hs : Expr.Runs m a P 15 (span v k) (spanExpr (reg 2) (reg 1)) :=
    spanTight_ok (slot_ok m 2 (s:=a) (x:=v) rfl (by omega))
      (slot_ok m 1 (s:=a) (x:=k) rfl (by omega)) hP (by omega)
  have hL : Expr.Runs m a P 17 L
      (op .add (spanExpr (reg 2) (reg 1)) (lit 1)) :=
    add_ok hs (lit_ok _ _ (by omega)) (by omega)
  have ht' : Expr.Runs m (push a L) P 1 t (reg 4) :=
    slot_ok m 4 (s:=push a L) rfl (by omega)
  have he : Expr.Runs m (push (push a L) t) P 3 (t+L)
      (op .add (reg 0) (reg 1)) :=
    add_ok (slot_ok m 0 (s:=push (push a L) t) (x:=t) rfl (by omega))
      (slot_ok m 1 (s:=push (push a L) t) (x:=L) rfl (by dsimp [L]; omega)) (by omega)
  let u := push (push (push a L) t) (t+L)
  have hv' : Expr.Runs m u P 1 v (reg 5) :=
    slot_ok m 5 (s:=u) rfl (by omega)
  have hk' : Expr.Runs m u P 1 k (reg 4) :=
    slot_ok m 4 (s:=u) rfl (by omega)
  have htwo := mul_ok (lit_ok m u (show 2 ≤ P by omega)) hk' (by omega : 2*k ≤ P)
  have hsum := add_ok (add_ok hv' htwo (by omega)) (lit_ok m u (show 2 ≤ P by omega))
    (by omega : v+2*k+2 ≤ P)
  have hw' : Expr.Runs m u P 11 w (widthExpr d) :=
    add_ok (mul_ok (lit_ok _ _ hdP) hsum (by omega)) (lit_ok _ _ (by omega)) hw
  have hk'' : Expr.Runs m (push u w) P 1 k (reg 5) :=
    slot_ok m 5 (s:=push u w) rfl (by omega)
  have hh := Cmd.save_ok hL (Cmd.save_ok ht' (Cmd.save_ok he
    (Cmd.save_ok hw' (Cmd.save_ok hk'' hq))))
  exact hh.mono (by omega)

end BSV2.Appendix.Gen.Emit.Bank