import BSV2.LunaMovesStaticROMImage

/-! Fetch from the stored arrays, widening only the selected microinstruction. -/
namespace BSV2.RAM.Machine.UnitStep.StaticROM
open BitCost
variable {P : List Instr} {bits : ℕ}

def microStep (im : Image P) (hb : 8 ≤ 2^bits) (o : Op)
    (x y : BitVec bits) (s : Primitive.State bits) : Option (Primitive.State bits) := do
  let rom ← im.micros[opIndex o]?
  let i ← rom[s.pc.val]?
  return Primitive.act x y s (widen bits hb i)

private theorem widened_array (hb : 8 ≤ 2^bits) (o : Op) :
    (micro o).map (widen bits hb) = code bits o :=
  Array.toList_inj.mp (by simpa using micro_widen hb o)

theorem microStep_eq (im : Image P) (hb : 8 ≤ 2^bits) (o : Op)
    (x y : BitVec bits) (s : Primitive.State bits) :
    microStep im hb o x y s = Primitive.arrayStep (code bits o) x y s := by
  have he := widened_array hb o
  cases hf : (micro o)[s.pc.val]? with
  | none =>
    have hh : (code bits o)[s.pc.val]? = none := by
      rw [← he]
      simp [hf]
    simp [microStep, Primitive.arrayStep, im.micro_get, hf, hh]
  | some i =>
    have hh : (code bits o)[s.pc.val]? = some (widen bits hb i) := by
      rw [← he]
      simp [hf]
    simp [microStep, Primitive.arrayStep, im.micro_get, hf, hh]

end BSV2.RAM.Machine.UnitStep.StaticROM
