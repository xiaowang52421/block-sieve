import BSV2.LunaSectionDirectoryArgs
import BSV2.LunaSelectListShift

/-! Convert an input list with a leading count into a fixed page. The
count is retained in the first cell after the page. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Expr
noncomputable section

private theorem span_value_le (v k : ℕ) : v ≤ span v k := by
  have hp : 0 < (2*2^k)*(k+1) := by positivity
  unfold span
  calc
    v ≤ v*((2*2^k)*(k+1)) := Nat.le_mul_of_pos_right _ hp
    _ = v*(2*2^k)*(k+1) := by ring
    _ ≤ 4*(v*(2*2^k)*(k+1))+2*2^k := by omega

def listPage (v : ℕ) : Cmd :=
  .save (Expr.load (lit 0)) (.save (spanExpr (lit v) (reg 1))
    (.save (op .add (op .mul (lit 4) (reg 1)) (op .shl (lit 1) (reg 2)))
      (.seq RAM.Directory.shift (.store (reg 1) (reg 2)))))

theorem listPage_ok {P k v : ℕ} {m : Mem}
    (h4 : 4 ≤ P) (hS : span v k+1 ≤ P) (hl : 4*m 0+2^k ≤ span v k)
    (hv : ∀ i, i ≤ P → m i ≤ P) :
    ∃ m', Cmd.Runs m (push 0 k) P (512*(span v k+1)) m' (listPage v) ∧
      m' (span v k) = m 0 ∧
      ∀ i < span v k, m' i = if i < 4*m 0+2^k then m (i+1) else 0 := by
  have hvP : v ≤ P := (span_value_le v k).trans (by omega)
  have hkP : k ≤ P := by have h := (span_ge v k).1.trans (span_ge v k).2; omega
  have hpP : 2^k ≤ P := by have h := (span_ge v k).2; omega
  have hc : Expr.Runs m (push 0 k) P 2 (m 0) (Expr.load (lit 0)) :=
    read_ok (lit_ok _ _ (Nat.zero_le _)) rfl (hv 0 (Nat.zero_le _))
  have hs : Expr.Runs m (push (push 0 k) (m 0)) P 15 (span v k)
      (spanExpr (lit v) (reg 1)) :=
    spanTight_ok (lit_ok _ _ hvP)
      (slot_ok m 1 (s:=push (push 0 k) (m 0)) (x:=k) rfl hkP) h4 hS
  let a := push (push (push 0 k) (m 0)) (span v k)
  let len := 4*m 0+2^k
  have hpow : Expr.Runs m a P 3 (2^k) (op .shl (lit 1) (reg 2)) := by
    have hh : Expr.Runs m a P 3 (1 <<< k) (op .shl (lit 1) (reg 2)) :=
      Expr.op_ok .shl (lit_ok _ _ (by omega))
        (slot_ok m 2 (s:=a) (x:=k) rfl hkP)
        (by simpa only [RAM.Op.run, Nat.shiftLeft_eq, one_mul] using hpP)
    simpa only [Nat.shiftLeft_eq, one_mul] using hh
  have hlen : 4*m 0+2^k ≤ P := hl.trans (by omega)
  have hmul : 4*m 0 ≤ P := (Nat.le_add_right _ _).trans hlen
  have he : Expr.Runs m a P 7 len
      (op .add (op .mul (lit 4) (reg 1)) (op .shl (lit 1) (reg 2))) :=
    add_ok (mul_ok (lit_ok _ _ h4)
      (slot_ok m 1 (s:=a) (x:=m 0) rfl (hv 0 (Nat.zero_le _))) hmul)
      hpow hlen
  obtain ⟨z,hz,hzr⟩ := RAM.Directory.shift_ok
    (s:=push a len) (m:=m) (len:=len) (span:=span v k) rfl rfl hl hS hv
  have hout : Cmd.Runs z (push a len) P 3 (write z (span v k) (m 0))
      (.store (reg 1) (reg 2)) :=
    Cmd.store_ok (slot_ok z 1 (s:=push a len) (x:=span v k) rfl (by omega))
      (slot_ok z 2 (s:=push a len) (x:=m 0) rfl (hv 0 (Nat.zero_le _)))
  have hr := Cmd.save_ok hc (Cmd.save_ok hs (Cmd.save_ok he (Cmd.seq_ok hz hout)))
  refine ⟨write z (span v k) (m 0),?_,?_,?_⟩
  · exact hr.mono (by omega)
  · simp [write]
  · intro i hi
    simpa [write, show i ≠ span v k by omega] using hzr i hi

end
end BSV2.Appendix.Gen.Emit.Bank