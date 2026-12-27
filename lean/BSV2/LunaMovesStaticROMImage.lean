import BSV2.LunaMovesStaticROMCode

/-! An image stores the main array and all thirteen three-bit micro arrays. -/
namespace BSV2.RAM.Machine.UnitStep.StaticROM
open BitCost

def opIndex : Op → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .lt => 5 | .eq => 6 | .min => 7 | .band => 8 | .bor => 9
  | .bxor => 10 | .shl => 11 | .shr => 12

def bank : Array (Array (Primitive.Instr 3)) :=
  #[micro .add, micro .sub, micro .mul, micro .div, micro .mod,
    micro .lt, micro .eq, micro .min, micro .band, micro .bor,
    micro .bxor, micro .shl, micro .shr]

theorem bank_get (o : Op) : bank[opIndex o]? = some (micro o) := by
  cases o <;> rfl

structure Image (P : List Instr) where
  main : Array Instr
  micros : Array (Array (Primitive.Instr 3))
  main_ok : main.toList = P
  micros_ok : ∀ o, micros[opIndex o]? = some (micro o)

def image (P : List Instr) : Image P :=
  ⟨P.toArray, bank, by simp, bank_get⟩

theorem Image.main_eq {P : List Instr} (im : Image P) : im.main = P.toArray :=
  Array.toList_inj.mp (by simpa using im.main_ok)

theorem Image.micro_get {P : List Instr} (im : Image P) (o : Op) :
    im.micros[opIndex o]? = some (micro o) := im.micros_ok o

end BSV2.RAM.Machine.UnitStep.StaticROM
