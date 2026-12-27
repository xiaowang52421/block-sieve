import BSV2.MachineStep

/-! Flatten structured code with absolute branch and loop addresses. -/
namespace BSV2.RAM.Machine
open Lower

def codeSize : Code → ℕ
  | .lit .. | .mov .. | .load .. | .store .. | .op .. => 1
  | .seq a b => codeSize a + codeSize b
  | .branch _ a b => 1 + codeSize a + 1 + codeSize b
  | .loop _ b => 1 + codeSize b + 1

def flatten : Code → ℕ → List Instr
  | .lit d x, _ => [.lit d x]
  | .mov d a, _ => [.mov d a]
  | .load d a, _ => [.load d a]
  | .store a v, _ => [.store a v]
  | .op d o a b, _ => [.op d o a b]
  | .seq a b, base => flatten a base ++ flatten b (base+codeSize a)
  | .branch t a b, base =>
      [.bz t (base+1+codeSize a+1)] ++ flatten a (base+1) ++
      [.jump (base+1+codeSize a+1+codeSize b)] ++ flatten b (base+1+codeSize a+1)
  | .loop t b, base =>
      [.bz t (base+1+codeSize b+1)] ++ flatten b (base+1) ++ [.jump base]

@[simp] theorem flatten_length (c : Code) (base : ℕ) :
    (flatten c base).length = codeSize c := by
  induction c generalizing base <;> simp [flatten, codeSize, *, List.length_append] <;> omega

/-- A block occupies its stated absolute addresses in an arbitrary program. -/
def AtBlock (P : List Instr) (base : ℕ) (block : List Instr) : Prop :=
  ∀ i a, block[i]? = some a → P[base+i]? = some a

namespace AtBlock
variable {P L R : List Instr} {base : ℕ}

theorem left (h : AtBlock P base (L++R)) : AtBlock P base L := by
  intro i a hi
  have hl : i < L.length := (List.getElem?_eq_some_iff.mp hi).choose
  exact h i a (by rw [List.getElem?_append_left hl]; exact hi)

theorem right (h : AtBlock P base (L++R)) : AtBlock P (base+L.length) R := by
  intro i a hi
  have hr := h (L.length+i) a (by
    rw [List.getElem?_append_right (by omega : L.length ≤ L.length+i),
      Nat.add_sub_cancel_left]; exact hi)
  simpa only [Nat.add_assoc] using hr

theorem head {a : Instr} {L : List Instr} (h : AtBlock P base (a::L)) :
    P[base]? = some a := by
  simpa only [Nat.add_zero] using h 0 a rfl

theorem self (P : List Instr) : AtBlock P 0 P := by
  intro i a hi
  simpa only [Nat.zero_add] using hi

end AtBlock
end BSV2.RAM.Machine
