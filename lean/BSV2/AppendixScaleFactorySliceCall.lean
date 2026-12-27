import BSV2.AppendixScaleFactorySlicePlacement
import BSV2.RAMWorkCall

/-! Arity-independent caller interface. The raw dimensions and the
three direction bits determine all 36 arguments, including both gaps. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {X : Type} {Γ : Gen.Emit.Frame X} {b c p d r l : ℕ} {f : Provider b}

structure Call where
  m : ℕ
  S : ℕ
  t : ℕ
  L : ℕ
  G : ℕ
  F : ℕ
  N : ℕ
  U : ℕ
  n : ℕ
  k : ℕ
  D : ℕ
  j : ℕ
  neg : Bool
  adj : Bool
  rev : Bool

namespace Call
variable (y : Call)

def firstAt (c : ℕ) := boardAt y.m c y.t
def arrayAt (c : ℕ) := dataAt y.m c y.t
def layout (c : ℕ) := board (y.firstAt c) y.G y.F y.N y.U (2*y.n) y.k
def staging (c : ℕ) := (y.layout c).stop y.N y.U y.S

def args (c : ℕ) :=
  let w := y.layout c
  let h := w.ports
  [y.U,y.L,h.inv,h.front,y.t,h.directory,2*y.n,w.data,w.temp,w.gate,
    (direction y.adj y.rev).toNat,y.k,y.G,y.F,y.N,h.radix,h.gate,h.rank,h.mask,h.input,h.tables,
    width y.G y.F y.U,offset y.G y.F y.N y.U,Grid.reserved y.N,
    w.reference,w.mirror,w.alphabet,w.switches,y.D,y.j,ell y.m,y.neg.toNat,
    y.staging c,y.adj.toNat,y.arrayAt c,y.S]

theorem args_eq (f : Provider b) (c : ℕ) (s : Mem) :
    frame s (y.args c)=Mode.siteRegs (push s y.S) (f.plan y.m y.S y.t)
      (y.firstAt c) y.L y.G y.F y.N y.U y.n y.k y.S y.D y.j (ell y.m) (y.arrayAt c)
      y.neg y.adj y.rev := by
  unfold Mode.siteRegs start Board.startRegs replay
  rw [f.base]
  rfl

end Call

structure Available (Γ : Gen.Emit.Frame X) (q : X → Call) : Prop where
  input : Quick Γ (fun x => (q x).m)
  resolution : Quick Γ (fun x => (q x).S)
  origin : Quick Γ (fun x => (q x).t)
  lanes : Quick Γ (fun x => (q x).L)
  axes : Quick Γ (fun x => (q x).G)
  stride : Quick Γ (fun x => (q x).F)
  volume : Quick Γ (fun x => (q x).N)
  order : Quick Γ (fun x => (q x).U)
  ticks : Quick Γ (fun x => (q x).n)
  groups : Quick Γ (fun x => (q x).k)
  width : Quick Γ (fun x => (q x).D)
  index : Quick Γ (fun x => (q x).j)
  level : Quick Γ (fun x => ell (q x).m)
  negative : Quick Γ (fun x => (q x).neg.toNat)
  adjoint : Quick Γ (fun x => (q x).adj.toNat)
  reverse : Quick Γ (fun x => (q x).rev.toNat)

variable {a z : X → ℕ}

theorem maxQuick (h : Quick Γ a) (g : Quick Γ z) :
    Quick Γ (fun x => max (a x) (z x)) :=
  (h.add (g.sub h)).congr (fun _ => by omega)

theorem powQuick (h : Quick Γ a) (i : ℕ) :
    Quick Γ (fun x => a x^i) :=
  h.pow (.const i) (.const i) (h.wide.raised i)

theorem wordWide (h : Quick Γ a) (i : ℕ) :
    Wide Γ (fun x => 2^RAM.wordBits (a x) i-1) := by
  apply (((h.wide.add (.const 2)).mul (.const 2)).raised i).mono
  intro x
  rw [RAM.wordBits,pow_mul,pow_succ]
  exact (Nat.sub_le _ _).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))) _)

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice

