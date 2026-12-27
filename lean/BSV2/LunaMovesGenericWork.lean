import BSV2.LunaMovesGenericCold
import BSV2.AppendixScaleFactorySlicePorts

/-! Compose cold uniform-shear calls with the caller's actual argument
expressions. The charge includes evaluating and saving every argument. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode
open RAM RAM.Expr Gen.Emit
variable {b : ℕ} [NeZero b] {α : ℝ} (op : Mode) (U : Bank.UniformShear b α)
variable {l c p : ℕ} {q : Call} {u : Mem} {time : ℕ} {post : Mem → Prop}

def GenericPerforms (l c p : ℕ) (q : Call) (u : Mem) (time : ℕ) (post : Mem → Prop) :=
  ∀ s, ∃ v, Cmd.Runs u (frame s (q.args (2*c))) (2^RAM.wordBits q.m (p+2)-1)
    time v (op.genericCold (l:=l) U) ∧ post v

variable {X : Type} {Γ : Gen.Emit.Frame X} {qs : X → Call} {costs : X → ℕ} {posts : X → Mem → Prop}

theorem genericWork (ha : Available Γ qs)
    (hr : ∀ x, op.GenericPerforms U l c p (qs x) (Γ.mem x) (costs x) (posts x)) :
    Work Γ costs posts :=
  Work.call (op.genericCold (l:=l) U) (ha.args (2*c)) (wordWide ha.input (p+2))
    (fun x => hr x (Γ.regs x))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode

