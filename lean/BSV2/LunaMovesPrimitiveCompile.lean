import BSV2.LunaMovesPrimitiveBase

/-! Relocate a bit-cost expression into a finite instruction block. -/
namespace BSV2.RAM.Machine.BitCost.Primitive

def size : Code → ℕ
  | .prim _ | .copyX | .copyY | .zero | .one => 1
  | .ifLtXY a b | .ifLtYX a b | .ifEq a b => 3 + size a + size b

def branch (w base : ℕ) (test : Test) (na nb : ℕ)
    (yes no : List (Instr w)) : List (Instr w) :=
  [.cmp test, .brFalse (addr w (base+3+na))] ++
    yes ++ [.jump (addr w (base+3+na+nb))] ++ no

def compile (w base : ℕ) : Code → List (Instr w)
  | .prim op => [.prim op]
  | .copyX => [.copyX]
  | .copyY => [.copyY]
  | .zero => [.zero]
  | .one => [.one]
  | .ifLtXY a b => branch w base .ltXY (size a) (size b)
      (compile w (base+2) a) (compile w (base+3+size a) b)
  | .ifLtYX a b => branch w base .ltYX (size a) (size b)
      (compile w (base+2) a) (compile w (base+3+size a) b)
  | .ifEq a b => branch w base .eq (size a) (size b)
      (compile w (base+2) a) (compile w (base+3+size a) b)

@[simp] theorem compile_length (w base : ℕ) (c : Code) :
    (compile w base c).length = size c := by
  induction c generalizing base with
  | prim | copyX | copyY | zero | one => rfl
  | ifLtXY a b ia ib | ifLtYX a b ia ib | ifEq a b ia ib =>
    simp only [compile, branch, List.length_append, List.length_cons,
      List.length_nil, ia, ib, size]
    omega

/-- A block occurs at the indicated word address in the instruction ROM. -/
def At {w : ℕ} (rom : List (Instr w)) (base : ℕ) (block : List (Instr w)) :=
  ∀ i a, block[i]? = some a → rom[base+i]? = some a

namespace At
variable {w base : ℕ} {rom a b : List (Instr w)} {i : Instr w}

theorem left (h : At rom base (a++b)) : At rom base a := by
  intro k x hx
  have hk : k < a.length := (List.getElem?_eq_some_iff.mp hx).choose
  exact h k x (by rw [List.getElem?_append_left hk]; exact hx)

theorem right (h : At rom base (a++b)) : At rom (base+a.length) b := by
  intro k x hx
  have hh := h (a.length+k) x (by
    rw [List.getElem?_append_right (by omega : a.length ≤ a.length+k),
      Nat.add_sub_cancel_left]
    exact hx)
  simpa only [Nat.add_assoc] using hh

theorem head {xs : List (Instr w)} (h : At rom base (i::xs)) :
    rom[base]? = some i := by
  simpa only [Nat.add_zero] using h 0 i rfl

theorem self (a : List (Instr w)) : At a 0 a := by
  intro k x hx
  simpa only [Nat.zero_add] using hx

end At

end BSV2.RAM.Machine.BitCost.Primitive
