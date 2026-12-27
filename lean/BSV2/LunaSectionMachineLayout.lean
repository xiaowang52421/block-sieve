import BSV2.LunaSectionMachineArray

/-! A fixed finite register file suffices for all instructions in the
read-only code array, including every reachable load and store. -/
namespace BSV2.RAM.Machine
variable {P : List Instr} {code : Array Instr} {i d a b : ℕ}

theorem array_instruction_slots (hc : code.toList = P) (h : code[i]? = some (a' : Instr)) :
    a'.slots ≤ slots P :=
  slots_le ((array_fetch_eq hc i).symm.trans h)

theorem array_load_slots (hc : code.toList = P) (h : code[i]? = some (.load d a)) :
    d < slots P ∧ a < slots P := by
  have hs := array_instruction_slots hc h
  change max d a+1 ≤ slots P at hs
  omega

theorem array_store_slots (hc : code.toList = P) (h : code[i]? = some (.store a b)) :
    a < slots P ∧ b < slots P := by
  have hs := array_instruction_slots hc h
  change max a b+1 ≤ slots P at hs
  omega

theorem array_op_slots {o : Op} (hc : code.toList = P) (h : code[i]? = some (.op d o a b)) :
    d < slots P ∧ a < slots P ∧ b < slots P := by
  have hs := array_instruction_slots hc h
  change max d (max a b)+1 ≤ slots P at hs
  omega

theorem put_at {M R : ℕ} (w : Data M R) (a v : Fin M) :
    (w.put a v).mem a = v := Function.update_self ..

theorem put_other {M R : ℕ} (w : Data M R) {a v i : Fin M} (hi : i ≠ a) :
    (w.put a v).mem i = w.mem i := Function.update_of_ne hi ..

end BSV2.RAM.Machine

