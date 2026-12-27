import BSV2.AppendixScaleAxisTable

/-! One target row. Slots h and h+1 hold the source and stride.
The packed product accumulator and its reusable scratch follow. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l N n k a d p t u h r q w j i F G c g f o R : ℕ}
  {m s v z : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)} {x : Address I}


def room (U : ℕ) := 2+U+constSize U
def workRegs (s : Mem) (U G F r u q g a d h x : ℕ) :=
  frame s [U,G,F,r,u,q,g,a,d,h,x]
def init := Cmd.seq (.store (reg 9) (lit 0))
  (.seq (.store (op .add (reg 9) (lit 1)) (lit 1))
    (.call [reg 0,op .add (reg 9) (lit 2)] identity))

def strideAddr := op .add (reg 10) (lit 1)
def stride := Expr.load strideAddr
def width := indexE 4 (reg 0)
def digit := op .mod (op .div (reg 11) stride) width
def letter := op .add (op .mul (reg 0) (reg 3)) digit
def active := indexE 7 (reg 0)
def actual := branch active (indexE 5 letter) digit
def factorAt := op .add (reg 6) (op .mul letter (reg 1))
def accumulate (b l : ℕ) := Cmd.branch active
  (.call [reg 1,reg 8,reg 9,factorAt,op .add (reg 10) (lit 2)] (update b l)) .skip
def record := Cmd.seq
  (.store (reg 10) (op .add (Expr.load (reg 10)) (op .mul actual stride)))
  (.store strideAddr (op .mul stride width))
def step (b l : ℕ) := Cmd.seq (accumulate b l) record
def process (b l : ℕ) := Cmd.seq init (.repeatN (reg 1) (step b l))

def startTime (U : ℕ) := 17+U*10
def stepTime (b U : ℕ) := 100+updateTime b U
def processTime (b G U : ℕ) := startTime U+3+G*(stepTime b U+3)

structure Input (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (M : ∀ i, Mono (I i) E)
    (J : Finset (Fin G)) (m : Mem) (r F u q g a d c : ℕ) : Prop where
  rows : Rows W C M m r F u q c
  mask : Mask J m g c
  tables : Tables m a d U W.relation
  inverse : a+U≤c
  front : d+U≤c

theorem Input.transfer (hv : Input W C M J m r F u q g a d c)
    (hk : ∀ j, j<c → v j=m j) : Input W C M J v r F u q g a d c := by
  have ha := hv.inverse
  have hd := hv.front
  exact ⟨hv.rows.transfer hk,hv.mask.transfer hk,
    ⟨hv.tables.degree,fun j => (hk _ (by omega)).trans (hv.tables.front j),
      fun j => (hk _ (by omega)).trans (hv.tables.inverse j)⟩,ha,hd⟩

structure Setup (b B l U G F N c h : ℕ) : Prop where
  fit : Fit b 1 B l (2*U)
  arity : G≤B
  stride : F≤B
  size : N≤B
  before : c≤h
  scratch : h+room U≤B

structure State (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (M : ∀ i, Mono (I i) E)
    (J : Finset (Fin G)) (x : Address I) (m : Mem) (h k : ℕ) : Prop where
  index : m h=sourcePart C (shifted M J x) k
  radix : m (h+1)=base I k
  packed : Vector m (h+2) (spread 1 (W.encode (multiplier (Mono.mask M J) x k)))

theorem Setup.limits (env : Setup b B l U G F N c h) :
    c≤h ∧ h+2+U+constSize U≤B ∧ h+2≤B ∧ 0<U ∧ 2≤B := by
  have hf := env.fit.order
  have hh := env.scratch
  unfold room at hh
  exact ⟨env.before,by omega,by omega,by omega,by omega⟩

def loopRegs (s : Mem) (U G F r u q g a d h x i : ℕ) :=
  push (workRegs s U G F r u q g a d h x) i

end BSV2.Appendix.Product.Machine.Scale.Axis
