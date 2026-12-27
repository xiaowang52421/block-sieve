import BSV2.AppendixGridCoordinates

/-!
External registers [rank, lanes, cache, ledger, compact data,
scratch, direction]. N, V and M are read from the ledger. The gate
scratch begins immediately after the single reusable cube row.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}

def runRegs (s : Mem) (e L t o u a : ℕ) (p : Bool) :=
  frame s [e,L,t,o,u,a,p.toNat]

def loopRegs (s : Mem) (e L t o u a N V M : ℕ) (p : Bool) :=
  frame (runRegs s e L t o u a p) [a+V,M,V,N]

def mapStart := op .add (reg 8) (lit 3)

def rowArgs : List Expr :=
  [reg 3,mapStart,op .add (reg 9) (op .mul (reg 0) (reg 3)),
   reg 10,reg 2,reg 6,reg 7,reg 1,reg 11,op .add mapStart (reg 4),
   op .add mapStart (op .mul (lit 2) (reg 4))]

def loop (driver : Bank.Driver) := Cmd.repeatN (reg 4) (.call rowArgs (pass driver))

def execute (driver : Bank.Driver) :=
  Cmd.save (Expr.load (reg 3))
    (.save (Expr.load (op .add (reg 4) (lit 1)))
      (.save (Expr.load (op .add (reg 5) (lit 2)))
        (.save (op .add (reg 8) (reg 1)) (loop driver))))

def loopTime (P : Bank.Plan b) (D : Layout I) (e : ℕ) :=
  3+e*(41+passTime P D)

def duration (P : Bank.Plan b) (D : Layout I) (e : ℕ) :=
  17+loopTime P D e

theorem rowArgs_ok [NeZero b] (env : Room P D B L e o u a R) (hp : P.Sound)
    (s m : Mem) (p : Bool) (j : Fin e) :
    let f := loopRegs s e L P.base o u a (total I) D.V D.M p
    Args m (push f j.val) B 38
      [D.V,routeAt o,u+j.val*D.V,a,D.M,L,P.base,a+D.V,p.toNat,
        widthAt o (total I),offsetAt o (total I)] rowArgs := by
  let f := push (loopRegs s e L P.base o u a (total I) D.V D.M p) j.val
  have h₂ := env.base
  have hM := D.blocks_le
  have hu := env.row j
  have ho := env.ledger
  have hd := env.fits
  have ht := hp.header.trans env.cache
  unfold storage at ho
  have h₀ := Expr.slot_ok m 0 (s:=f) (x:=j.val) rfl (j.isLt.le.trans env.rank)
  have h₁ := Expr.slot_ok m 1 (s:=f) (x:=a+D.V) rfl ((Nat.le_add_right ..).trans hd)
  have h₃ := Expr.slot_ok m 2 (s:=f) (x:=D.M) rfl (show D.M ≤ B by omega)
  have h₄ := Expr.slot_ok m 3 (s:=f) (x:=D.V) rfl (show D.V ≤ B by omega)
  have h₅ := Expr.slot_ok m 4 (s:=f) (x:=total I) rfl (show total I ≤ B by omega)
  have h₆ := Expr.slot_ok m 6 (s:=f) (x:=L) rfl (Nat.lt_two_pow_self.le.trans env.space.span)
  have h₇ := Expr.slot_ok m 7 (s:=f) (x:=P.base) rfl (show P.base ≤ B by omega)
  have h₈ := Expr.slot_ok m 8 (s:=f) (x:=o) rfl (show o ≤ B by omega)
  have h₉ := Expr.slot_ok m 9 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have h₁₀ := Expr.slot_ok m 10 (s:=f) (x:=a) rfl (show a ≤ B by omega)
  have h₁₁ := Expr.slot_ok m 11 (s:=f) (x:=p.toNat) rfl (p.toNat_le.trans (show 1 ≤ B by omega))
  have h₁₂ := add_ok h₈ (lit_ok m f h₂) (by omega)
  have h₁₃ := add_ok h₉ (mul_ok h₀ h₄ (by omega)) (by omega)
  have h₁₄ := add_ok h₁₂ h₅ (by omega)
  have h₁₅ := add_ok h₁₂ (mul_ok (lit_ok m f (show 2 ≤ B by omega)) h₅ (by omega)) (by omega)
  exact .cons h₄ (.cons h₁₂ (.cons h₁₃ (.cons h₁₀ (.cons h₃ (.cons h₆ (.cons h₇
    (.cons h₁ (.cons h₁₁ (.cons h₁₄ (.cons h₁₅ .nil))))))))))

end BSV2.Appendix.Gen.Emit.Grid
