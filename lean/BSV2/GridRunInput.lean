import BSV2.RAMWarmLevel
import BSV2.GenGridNumber
import BSV2.GenSegmentClock
import BSV2.GridCircuit

/-! Inputs for a general, uniformly visible tensor product. The monic quotient, address alphabets, support, synchronized program, and the number of packed instances can vary independently. The input registers are allowed to specify the local tables, but do not specify a circuit for the transform. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

structure Input (p d : ℕ) where
  n : ℕ
  r : ℕ
  G : ℕ
  F : ℕ
  ticks : ℕ
  h : ℕ
  I : Fin G → Type
  finite : ∀ i, Fintype (I i)
  decideEq : ∀ i, DecidableEq (I i)
  keys : @Radix.Letters G I finite
  Q : (ZMod (p^(d+1)))[X]
  tape : ∀ i, ℕ → Sync.Tick (AdjoinRoot Q) (I i)
  support : Finset (SparseCount.Address I)
  args : Mem

attribute [instance] Input.finite Input.decideEq

namespace Input
variable {p d : ℕ}
abbrev N (x : Input p d) := Grid.total x.I
abbrev U (x : Input p d) := x.Q.natDegree
def payload (x : Input p d) := x.N*x.r
def lanes (x : Input p d) := Boundary.lanes (p^(d+1)) (H x.n)
def packs (x : Input p d) := chunks x.r x.lanes

/-- Dimensions available in the input header. The support itself is supplied as
an address bitmap in memory. The remaining registers describe the local factors. -/
def regs (x : Input p d) : Mem :=
  frame x.args [x.n,x.N,x.r,x.U,x.G,x.F,x.ticks,x.h,H x.n,ell x.n,x.lanes,x.packs]

structure Size (x : Input p d) (C D : ℕ) : Prop where
  large : 16000 ≤ ell x.n
  room : RAM.limit x.n ≤ x.n+2
  extent : x.N ≤ (x.n+2)^C
  groups : x.r ≤ (x.n+2)^C
  many : Supply.padding x.n ≤ x.r
  pad : ∃ j, x.G = 2^j
  axes : x.G ≤ 2*H x.n
  arity : ∀ i, Fintype.card (x.I i) ≤ x.F
  stride : x.F ≤ x.N
  small : x.F ≤ RAM.limit x.n
  rank : x.U ≤ 2^(7*ell x.n^3)
  steps : 2*x.ticks ≤ ell x.n^D
  nonempty : 0 < x.ticks
  height : x.h ≤ H x.n
  sparse : x.support.card*2^x.h ≤ x.N

end Input

structure Domain (p d : ℕ) where
  Index : Type
  data : Index → Input p d
  C : ℕ
  D : ℕ
  size : ∀ x, (data x).Size C D

variable {p d : ℕ}

def Domain.scope (A : Domain p d) : Scope A.Index where
  control := ⟨fun x => RAM.limit (A.data x).n,
    fun _ => Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _⟩
  words := ⟨fun x => (A.data x).n+2,fun _ => Nat.le_add_left ..⟩
  le x := (A.size x).room
  mem _ _ := 0
  regs x := (A.data x).regs
  free _ := 0
  room := .const 0

structure Family (p d : ℕ) extends Domain p d where
  field : Ext toDomain.scope (fun x => (data x).Q)
  atlas : Atlas toDomain.scope (m:=fun x => (data x).G) (I:=fun x => (data x).I)
    (fun x => (data x).keys)
  visible : atlas.Visible field (fun x => (data x).ticks) (fun x => (data x).tape)

end

end BSV2.RAM.GridRun
