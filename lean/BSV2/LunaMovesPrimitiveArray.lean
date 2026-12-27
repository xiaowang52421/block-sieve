import BSV2.LunaMovesPrimitiveCorrect

/-! The same small-step machine with indexed, read-only instruction storage. -/
namespace BSV2.RAM.Machine.BitCost.Primitive

def arrayStep {w : ℕ} (rom : Array (Instr w)) (x y : BitVec w) (s : State w) :
    Option (State w) := do
  let i ← rom[s.pc.val]?
  return act x y s i

def arrayRun {w : ℕ} (rom : Array (Instr w)) (x y : BitVec w) :
    ℕ → State w → Option (State w)
  | 0, s => some s
  | n+1, s => (arrayStep rom x y s).bind (arrayRun rom x y n)

theorem arrayStep_eq {w : ℕ} {rom : Array (Instr w)} {code : List (Instr w)}
    (h : rom.toList = code) (x y : BitVec w) (s : State w) :
    arrayStep rom x y s = step code x y s := by
  have hf : rom[s.pc.val]? = code[s.pc.val]? := by rw [← h]; simp
  simp only [arrayStep, step, hf]

theorem arrayRun_eq {w : ℕ} {rom : Array (Instr w)} {code : List (Instr w)}
    (h : rom.toList = code) (x y : BitVec w) (n : ℕ) (s : State w) :
    arrayRun rom x y n s = run code x y n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [arrayRun, run, arrayStep_eq h]
    cases step code x y s with
    | none => rfl
    | some v => exact ih v

theorem array_compile_run {w base : ℕ} (c : Code) (x y : BitVec w)
    {rom : Array (Instr w)} {code : List (Instr w)} (hr : rom.toList = code)
    (hb : base+size c < 2^w) (h : At code base (compile w base c))
    (s : State w) (hs : s.pc.val = base) :
    ∃ v, arrayRun rom x y (c.cost x y) s = some v ∧
      v.pc.val = base+size c ∧ v.out = c.eval x y := by
  rw [arrayRun_eq hr]
  exact compile_run c x y hb h s hs

theorem array_macro_run {w base : ℕ} (o : Op) (x y : BitVec w)
    {rom : Array (Instr w)} {code : List (Instr w)} (hr : rom.toList = code)
    (hb : base+size (macroCode o) < 2^w) (h : At code base (compile w base (macroCode o)))
    (s : State w) (hs : s.pc.val = base) :
    ∃ v, arrayRun rom x y ((macroCode o).cost x y) s = some v ∧
      v.pc.val = base+size (macroCode o) ∧ v.out = wordOp o x y := by
  rw [arrayRun_eq hr]
  exact macro_run o x y hb h s hs

theorem macro_array_size (w base : ℕ) (o : Op) :
    (compile w base (macroCode o)).toArray.size ≤ 5 := by
  simpa only [List.size_toArray, compile_length] using macro_size_le o

end BSV2.RAM.Machine.BitCost.Primitive
