import BSV2.LunaMovesUnitArithmeticSim

/-! Each arithmetic instruction executes precisely its selected macro path. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords

private theorem macro_cost_pos (o : Op) (x y : BitVec bits) :
    0 < (macroCode o).cost x y := by
  cases o <;> simp [macroCode, Code.cost] <;> split <;> omega

theorem arithmetic_run {P : List Instr} {bits R i j d : ℕ} {o : Op}
    {w u : WordState P bits R} {v : Data (2^bits) R} {x y : Fin (2^bits)}
    (hw : 5 < 2^bits) (hf : P.toArray[w.1.val]? = some (.op d o i j))
    (hx : w.2.read i = some x) (hy : w.2.read j = some y)
    (hl : o.legal y.val = true)
    (hs : w.2.set d (wordOp o (BitVec.ofFin x) (BitVec.ofFin y)).toNat = some v)
    (ha : advance P (w.1.val+1) v = some (enter u)) :
    run ((macroCode o).cost (BitVec.ofFin x) (BitVec.ofFin y)) (enter w) =
      some (enter u) := by
  have hb : 0+Primitive.size (macroCode o) < 2^bits :=
    (by simpa only [Nat.zero_add] using (Primitive.macro_size_le o).trans_lt hw)
  have hc : (code bits o).toList = Primitive.compile bits 0 (macroCode o) := by
    simp [code]
  have hfirst : (first bits).pc.val = 0 := rfl
  obtain ⟨z,hz,hp,ho⟩ := Primitive.array_macro_run o (BitVec.ofFin x) (BitVec.ofFin y)
    hc hb (Primitive.At.self _) (first bits) hfirst
  have hpc : z.pc.val = (code bits o).size := by
    simpa only [code, List.size_toArray, Primitive.compile_length, Nat.zero_add] using hp
  have hset : w.2.set d z.out.toNat = some v := by rw [ho]; exact hs
  exact simulate_arithmetic hf hx hy hl hset ha (macro_cost_pos o _ _) hz hpc

end BSV2.RAM.Machine.UnitStep

