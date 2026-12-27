import BSV2.AppendixScaleFactorySliceCall
import BSV2.ShearDriver

/-! The fixed calling convention for an arbitrary uniform shear source. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
variable {b c B t : ℕ} [NeZero b] {α : ℝ} {m s : Mem}
variable (U : Bank.UniformShear b α) (q : Call)

theorem Call.generic_args_eq (s : Mem) (c : ℕ) :
    frame s (q.args c) =
      Mode.siteRegs (push s q.S) (U.plan q.t (Nat.log 2 q.N))
        (q.firstAt c) q.L q.G q.F q.N q.U q.n q.k q.S q.D q.j
        (ell q.m) (q.arrayAt c) q.neg q.adj q.rev := by
  unfold Mode.siteRegs start Board.startRegs replay
  rfl

theorem Call.genericPrep_args (hN : q.N ≤ B) (he : ell q.m ≤ B) (ht : q.t ≤ B) :
    Args m (frame s (q.args c)) B 6 [q.N,ell q.m,q.t] [reg 14,reg 30,reg 4] :=
  .cons (slot_ok m 14 rfl hN) (.cons (slot_ok m 30 rfl he) (.cons (slot_ok m 4 rfl ht) .nil))

theorem Call.genericPrep_call {w : Mem} {time : ℕ} {code : Cmd}
    (hN : q.N ≤ B) (he : ell q.m ≤ B) (ht : q.t ≤ B)
    (hc : Cmd.Runs m (Bank.params (frame s (q.args c)) q.t (ell q.m) q.N) B time w code) :
    Cmd.Runs m (frame s (q.args c)) B (6+time) w
      (.call [reg 14,reg 30,reg 4] code) :=
  Cmd.call_ok (q.genericPrep_args (s:=s) hN he ht) hc

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
