import BSV2.AppendixScaleFactorySlicePorts

/-! The high-level caller need not supply any register equality.
Work.call synthesizes and charges all argument expressions and saves. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {X : Type} {Γ : Gen.Emit.Frame X} {b c p d r l : ℕ} {f : Provider b}

namespace Mode
variable (op : Mode)

def Performs (f : Provider b) (l c p : ℕ) (q : Call) (u : Mem) (time : ℕ)
    (post : Mem → Prop) :=
  ∀ s, ∃ v, Cmd.Runs u (frame s (q.args c)) (2^RAM.wordBits q.m (p+2)-1)
    time v (op.coldCode f l) ∧ post v

theorem work {q : X → Call} {time : X → ℕ} {post : X → Mem → Prop}
    (ha : Available Γ q)
    (hr : ∀ x, op.Performs f l c p (q x) (Γ.mem x) (time x) (post x)) :
    Work Γ time post :=
  Work.call (op.coldCode f l) (ha.args c) (wordWide ha.input (p+2))
    (fun x => hr x (Γ.regs x))

variable {q : Call} {u : Mem} {z t : ℕ} {P Q : Mem → Prop}

theorem Performs.post (h : op.Performs f l c p q u t P)
    (hp : ∀ v, P v → Q v) : op.Performs f l c p q u t Q := by
  intro s
  obtain ⟨v,hv,hs⟩ := h s
  exact ⟨v,hv,hp v hs⟩

theorem Performs.mono (h : op.Performs f l c p q u t P)
    (ht : t≤z) : op.Performs f l c p q u z P := by
  intro s
  obtain ⟨v,hv,hs⟩ := h s
  exact ⟨v,hv.mono ht,hs⟩

end Mode

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice

