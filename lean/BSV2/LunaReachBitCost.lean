import BSV2.LunaReachMachineShift

/-! Constant-size macros for the machine word operations. A comparison and
a conditional branch each cost one primitive instruction. Primitive logical
shifts return zero for counts at least the word width. -/
namespace BSV2.RAM.Machine.BitCost

inductive Prim where
  | add | sub | mul | div | mod | band | bor | bxor | shl | shr
  deriving DecidableEq, Repr

/-- The subtraction here is raw, modular word subtraction. -/
def Prim.eval : Prim → BitVec w → BitVec w → BitVec w
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .mod, x, y => x%y
  | .band, x, y => x &&& y
  | .bor, x, y => x ||| y
  | .bxor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat

/-- A macro has only primitive operations, copies, literal 0/1 loads, and
comparisons followed by conditional branches. The true path also executes
a jump to the common continuation. Only the path actually taken is counted. -/
inductive Code where
  | prim (op : Prim)
  | copyX | copyY | zero | one
  | ifLtXY (yes no : Code)
  | ifLtYX (yes no : Code)
  | ifEq (yes no : Code)
  deriving Repr

namespace Code

def eval : Code → BitVec w → BitVec w → BitVec w
  | .prim op, x, y => op.eval x y
  | .copyX, x, _ => x
  | .copyY, _, y => y
  | .zero, _, _ => 0
  | .one, _, _ => 1
  | .ifLtXY a b, x, y => if x<y then a.eval x y else b.eval x y
  | .ifLtYX a b, x, y => if y<x then a.eval x y else b.eval x y
  | .ifEq a b, x, y => if x=y then a.eval x y else b.eval x y

def cost : Code → BitVec w → BitVec w → ℕ
  | .prim _, _, _ | .copyX, _, _ | .copyY, _, _ | .zero, _, _ | .one, _, _ => 1
  | .ifLtXY a b, x, y => if x<y then 3+a.cost x y else 2+b.cost x y
  | .ifLtYX a b, x, y => if y<x then 3+a.cost x y else 2+b.cost x y
  | .ifEq a b, x, y => if x=y then 3+a.cost x y else 2+b.cost x y

end Code

def macroCode : Op → Code
  | .add => .prim .add
  | .sub => .ifLtXY .zero (.prim .sub)
  | .mul => .prim .mul
  | .div => .prim .div
  | .mod => .prim .mod
  | .lt => .ifLtXY .one .zero
  | .eq => .ifEq .one .zero
  | .min => .ifLtYX .copyY .copyX
  | .band => .prim .band
  | .bor => .prim .bor
  | .bxor => .prim .bxor
  | .shl => .prim .shl
  | .shr => .prim .shr

theorem macroCode_eval (o : Op) (x y : BitVec w) :
    (macroCode o).eval x y = wordOp o x y := by
  cases o <;> try rfl
  by_cases h : y<x
  · have hh : y.toNat < x.toNat := h
    have hn : ¬ x≤y := by change ¬ x.toNat ≤ y.toNat; omega
    simp [macroCode,Code.eval,wordOp,h,hn]
  · have hh : ¬ y.toNat < x.toNat := h
    have hn : x≤y := by change x.toNat ≤ y.toNat; omega
    simp [macroCode,Code.eval,wordOp,h,hn]
/-- Every operation costs at most four primitive instructions, including
comparison, branch and the jump to the common continuation. -/
theorem macroCode_cost (o : Op) (x y : BitVec w) :
    (macroCode o).cost x y ≤ 4 := by
  cases o <;> simp [macroCode,Code.cost] <;> split <;> omega

theorem macroCode_shl_large (x y : BitVec w) (h : w≤y.toNat) :
    ((macroCode .shl).eval x y).toNat = 0 := by
  rw [macroCode_eval]
  exact wordOp_shl_large x y h

theorem macroCode_shr_large (x y : BitVec w) (h : w≤y.toNat) :
    ((macroCode .shr).eval x y).toNat = 0 := by
  rw [macroCode_eval]
  exact wordOp_shr_large x y h

/-- The exact cost of a sequence of macros on their respective operands. -/
def totalCost : List (Op × BitVec w × BitVec w) → ℕ
  | [] => 0
  | (o,x,y)::xs => (macroCode o).cost x y + totalCost xs

theorem totalCost_le (xs : List (Op × BitVec w × BitVec w)) :
    totalCost xs ≤ 4*xs.length := by
  induction xs with
  | nil => simp [totalCost]
  | cons a xs ih =>
    rcases a with ⟨o,x,y⟩
    have h := macroCode_cost o x y
    simp only [totalCost,List.length_cons] at *
    omega
end BSV2.RAM.Machine.BitCost



