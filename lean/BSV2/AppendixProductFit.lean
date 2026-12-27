import BSV2.AppendixProductReflect

/-! Shared word-size and radix preconditions for nested products.
The address restriction is imposed separately at each actual call. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}

structure Fit (b L B l U : ℕ) : Prop where
  space : Space b L B
  modulus : ModFits b B
  order : 0<U
  small : l=2 ∨ l=3
  unit : IsUnit (l:ZMod b)
  threshold : 2^32≤B
  arithmetic : 144*U+144≤B

namespace Fit
variable (env : Fit b L B l U)
include env

theorem shrink (hu : 0<u) (hle : u≤U) : Fit b L B l u :=
  ⟨env.space,env.modulus,hu,env.small,env.unit,env.threshold,
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _).trans env.arithmetic⟩

theorem arena (hh : h+9*U^2≤B) : Arena b L B 1 U l h :=
  ⟨env.space,env.modulus,by decide,env.order,env.small,env.threshold,env.arithmetic,
    by rwa [storage,volume,one_mul]⟩

theorem single [Fact (1<b)] [NeZero L] (s : Mem)
    (ha : a+U≤h) (hd : d+U≤h) (hh : h+9*U^2≤B)
    (hx : Vector m a xs) (hy : Vector m d ys) :
    ∃ v, Cmd.Runs m (regs s L 1 U a d h) B (coefficient b*U*(bits U)^32) v
        (multiply b l) ∧
      Keeps h (9*U^2) m v ∧ Vector v h (linearProduct U xs ys) :=
  (env.arena hh).single s env.unit
    (Sources.before (by rw [one_mul];exact ha) (by rw [one_mul];exact hd) (by omega)) hx hy

omit env in
theorem product_limit (hh : h+9*U^2≤B) : h+2*U≤B := by
  have := Nat.le_self_pow (by decide : 2≠0) U
  omega

end Fit

def opRegs (s : Mem) (L U a d h : ℕ) := frame s [L,U,a,d,h]
def padStart (h U : ℕ) := h+U
def longStart (h U : ℕ) := h+3*U
def adjointSize (U : ℕ) := 3*U+9*(2*U)^2
def adjointTime (b U : ℕ) := 64+62*U+coefficient b*(2*U)*(bits (2*U))^32
def padAt := op .add (reg 4) (reg 1)
def longAt := op .add (reg 4) (op .mul (lit 3) (reg 1))
def adjointCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 2,padAt] reflectCode)
    (.seq (.call [reg 0,lit 1,op .mul (lit 2) (reg 1),padAt,reg 3,longAt] (multiply b l))
      (.call [reg 1,longAt,reg 4] sliceCode))


end BSV2.Appendix.Product.Machine
