import BSV2.AppendixScaleMemory

/-! Direct monomial transform into a disjoint output. A single scratch
area is reused at each target, regardless of transform direction. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


def regs (s : Mem) (L U N a d t p u h : ℕ) (rev : Bool) :=
  frame s [L,U,N,a,d,t,p,u,h,rev.toNat]
def source := indexE 6 (reg 0)
def inIndex := branch (reg 10) (reg 0) source
def outIndex := branch (reg 10) source (reg 0)
def rowAt (k : ℕ) (i : Expr) := op .add (reg k) (op .mul i (reg 2))
def buffer := rowAt 9 (reg 3)
def calcArgs := [reg 1,reg 2,reg 4,reg 5,rowAt 7 (reg 0),rowAt 8 inIndex,buffer,reg 10]
def moveArgs := [reg 2,op .add buffer (reg 2),rowAt 9 outIndex]
def single (b l : ℕ) := Cmd.seq (.call calcArgs (constantCode b l)) (.call moveArgs copyCode)
def replay (b l : ℕ) := Cmd.repeatN (reg 2) (single b l)
def service (b U : ℕ) := 57+constTime b U+11*U
def ticks (b N U : ℕ) := 3+N*(service b U+3)
def area (N U : ℕ) := N*U+constSize U

def stamp (s : Mem) (L U N a d t p u h : ℕ) (rev : Bool) (i : ℕ) :=
  push (regs s L U N a d t p u h rev) i

namespace Ready
variable (env : Ready b B L l U N a d t p u h)
include env

theorem limits : N≤B ∧ U≤B ∧ 2≤B ∧ h+N*U+U≤B := by
  have ht := env.source
  have hh := env.total
  have := env.fit.arithmetic
  unfold constSize at hh
  omega

omit [CommRing E] [Algebra (ZMod b) E] in
theorem cell (C : X ≃ Fin N) (T : Mono X E) (rev : Bool) (i : X) :
    Cell b L B l U a d (p+(C i).val*U) (u+(C (src T rev i)).val*U) (h+N*U) := by
  have ha := env.inverse
  have hd := env.front
  have hp := env.scales
  have hu := env.data
  have hh := env.total
  have := row_end p C i U
  have := row_end u C (src T rev i) U
  unfold constSize at hh
  exact ⟨env.fit,by omega,by omega,by omega,by omega,by omega⟩

theorem indices (s : Mem) (rev : Bool) (i : X) (hc : Deck W C T m t p) :
    let g := stamp s L U N a d t p u h rev (C i).val
    Runs m g B 6 (C (src T rev i)).val inIndex ∧ Runs m g B 6 (C (dst T rev i)).val outIndex := by
  let g := stamp s L U N a d t p u h rev (C i).val
  have ht := env.source
  have hh := env.limits.2.2.2
  have h₀ := slot_ok m 0 (s:=g) (x:=(C i).val) rfl (show (C i).val≤B by omega)
  have h₆ := slot_ok m 6 (s:=g) (x:=t) rfl (show t≤B by omega)
  have h₁₀ := slot_ok m 10 (s:=g) (x:=rev.toNat) rfl (show rev.toNat≤B by
    have := env.limits.2.2.1
    cases rev <;> simp;omega)
  have hl := read_ok (add_ok h₆ h₀ (by omega)) (hc.source i) (by omega)
  cases rev
  · exact ⟨no_ok h₁₀ _ hl,(no_ok h₁₀ _ h₀).mono (by decide)⟩
  · exact ⟨(yes_ok h₁₀ one_ne_zero h₀ _).mono (by decide),yes_ok h₁₀ one_ne_zero hl _⟩

end Ready

end BSV2.Appendix.Product.Machine.Scale
